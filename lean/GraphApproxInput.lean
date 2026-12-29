module

public import GraphInputs
public import PathApproxForms

/-! Extra bounds for normalization, extracted from the joint path event. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphApprox

open Degree LocalLaw PairTest CandidateNet Inference Matrix GraphInputs

variable {ℓ n p m R : ℕ} [NeZero ℓ] {F : Classes ℓ} {η ξ θ : Param ℓ} {P : Population ℓ}
  {B₁ B₂ C D c A K b l : ℝ} {e f : Triple ℓ} {v : Vertex n ℓ} {w : Fin p → ℝ}


abbrev Colors (n : ℕ) (B₂ : ℝ) (R : ℕ) :=
  Path.Color.Draws n (Path.Basis.walkCutoff n B₂) R

def Accurate (F : Classes ℓ) (B₂ : ℝ) (v : Vertex n ℓ) (colors : Colors n B₂ R) : Prop :=
  Path.Approx.Accurate (Path.fromGraph (CandidateNet.fit F v.1.2.1) v.1.2.1 v.1.2.2) colors

/-- These conditions concern the original data, before choosing colors. -/
structure Prepared (F : Classes ℓ) (B₁ B₂ : ℝ) (P : Population ℓ) (ξ : Param ℓ)
    (v : Vertex n ℓ) (w : Fin p → ℝ) (l K : ℝ) : Prop where
  control : GraphInputs.Control F B₁ B₂ P ξ v w l K
  bounded : ∀ e η, Entry F B₁ P ξ η e →
    Path.Basis.Bounded 1 4 (Path.fromTriple (CandidateNet.fit F v.1.2.1) e)
  lower : ∀ e η, Entry F B₁ P ξ η e →
    floorNorm F ≤ √(Path.Z (GraphInputs.rawMatrix F B₂ v.1.2.1 v.1.2.2 e))

theorem prepared_of_linked (h : Linked F B₁ B₂ P ξ v) (hv : v ∈ Good F B₁ B₂ D c C P)
    (hu : c * Path.scale n ≤ (floorNorm F)^2)
    (hh : GraphInputs.Control F B₁ B₂ P ξ v w l K) :
    Prepared F B₁ B₂ P ξ v w l K := by
  refine ⟨hh, fun _ _ he => (h.eligible _ _ he).1, ?_⟩
  intro e η he
  have hz := (abs_le.mp ((h.bounds hv).z ⟨(e, η),he⟩)).1
  have hδ := floorNorm_pos F
  have hm : 2 * floorNorm F ≤ ‖initial (CandidateNet.fit F v.1.2.1) e‖ := (h.eligible _ _ he).2.1
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hz, hu, pow_le_pow_left₀ (by positivity) hm 2, sq_nonneg (floorNorm F)]

def rawMatrix (F : Classes ℓ) (B₂ : ℝ) (colors : Colors n B₂ R) (g : Graph n) (a : Fin n → Fin ℓ)
    (e : Triple ℓ) : Path.Mat n :=
  let θ := CandidateNet.fit F g
  Path.Approx.raw (Path.fromGraph θ g a) colors (Path.fromTriple θ e)

def matrix (F : Classes ℓ) (B₂ : ℝ) (colors : Colors n B₂ R) (g : Graph n) (a : Fin n → Fin ℓ)
    (e : Triple ℓ) : Path.Mat n :=
  Path.normalized (rawMatrix F B₂ colors g a e)

def H (F : Classes ℓ) (B₂ : ℝ) (colors : Colors n B₂ R) (v : Vertex n ℓ) (e : Triple ℓ) :=
  matrix F B₂ colors v.1.2.1 v.1.2.2 e

/-- Equation (17) and the deterministic inequalities used in the diagram
bound. The same constant works for every entry from every scale. -/
structure Control (F : Classes ℓ) (B₁ B₂ : ℝ) (P : Population ℓ) (ξ : Param ℓ)
    (v : Vertex n ℓ) (w : Fin p → ℝ) (colors : Colors n B₂ R) (l K : ℝ) : Prop where
  large : 1 ≤ K
  aspect : Cycle.Diag.Aspect (Fin n) (Fin p) K
  positive : ∀ e η, Entry F B₁ P ξ η e → 0 < Path.Z (rawMatrix F B₂ colors v.1.2.1 v.1.2.2 e)
  symm : ∀ e η, Entry F B₁ P ξ η e → (H F B₂ colors v e).IsSymm
  second : ∀ e η, Entry F B₁ P ξ η e → ((H F B₂ colors v e)^2).trace = (n:ℝ)
  fourth : ∀ e η, Entry F B₁ P ξ η e → ((H F B₂ colors v e)^4).trace ≤ K * n
  signal : ∀ e η, Entry F B₁ P ξ η e →
    |Cycle.signal (H F B₂ colors v e) P.ν (X v) (direction w) - √l * affinity P η e| ≤ K * Path.scale n
  mixed : ∀ e η f θ, Entry F B₁ P ξ η e → Entry F B₁ P ξ θ f →
    |Path.innerTrace (H F B₂ colors v e) (H F B₂ colors v f) - ⟪image η e, image θ f⟫| ≤ K * Path.scale n
  level : ∀ e η, Entry F B₁ P ξ η e →
    |Cycle.signal (H F B₂ colors v e) P.ν (X v) (direction w)| ≤ 1 + K * log n * Path.scale n
  nu : P.ν ≤ K
  x : √(X v ⬝ᵥ X v) ≤ K
  u : √(direction w ⬝ᵥ direction w) ≤ K
  hx : ∀ e η, Entry F B₁ P ξ η e →
    Path.length (H F B₂ colors v e *ᵥ X v) ≤ K * log n

/-- Color sampling also perturbs the reference matrix, using exactly the same draws. -/
theorem Prepared.control_approx {colors : Colors n B₂ R} (h : Prepared F B₁ B₂ P ξ v w l K)
    (hs : Path.Approx.Small n (floorNorm F) K) (hc : Accurate F B₂ v colors) :
    Control F B₁ B₂ P ξ v w colors l (K+1) := by
  have he (e : Triple ℓ) (η : Param ℓ) (he : Entry F B₁ P ξ η e) :
      0 < Path.Z (rawMatrix F B₂ colors v.1.2.1 v.1.2.2 e) ∧
      Path.Approx.Near (GraphInputs.H F B₂ v e) (H F B₂ colors v e)
        (Path.Approx.tolerance n (floorNorm F)) :=
    Path.Approx.near_of_accurate hs.size (floorNorm_pos F) hs.raw hc
      (h.bounded _ _ he) (h.lower _ _ he)
  have u := h.control
  have hm : K ≤ K+1 := le_add_of_nonneg_right zero_le_one
  have hu (e : Triple ℓ) (η : Param ℓ) (hh : Entry F B₁ P ξ η e) :
      |Cycle.signal (H F B₂ colors v e) P.ν (X v) (direction w) -
        Cycle.signal (GraphInputs.H F B₂ v e) P.ν (X v) (direction w)| ≤ Path.scale n :=
    ((he _ _ hh).2.signal u.x u.u P.strength.le u.nu).trans hs.signal
  refine ⟨u.large.trans hm, u.aspect.mono hm, fun _ _ hh => (he _ _ hh).1,
    fun _ _ hh => (he _ _ hh).2.right,
    fun _ _ hh => Path.normalized_trace (he _ _ hh).1, ?_, ?_, ?_, ?_,
    u.nu.trans hm, u.x.trans hm, u.u.trans hm, ?_⟩
  · intro e η hh
    have hv := ((he _ _ hh).2.fourth hs.size).trans hs.fourth
    linarith only [u.fourth _ _ hh, (abs_le.mp hv).2]
  · intro e η hh
    exact (abs_sub_le _ _ _).trans ((add_le_add (hu _ _ hh) (u.signal _ _ hh)).trans_eq
      (by ring))
  · intro e η f θ hh hh'
    have hv := ((he _ _ hh).2.mixed (he _ _ hh').2 hs.size).trans hs.mixed
    exact (abs_sub_le _ _ _).trans ((add_le_add hv (u.mixed _ _ _ _ hh hh')).trans_eq
      (by ring))
  · intro e η hh
    have hv := abs_sub_abs_le_abs_sub
      (Cycle.signal (H F B₂ colors v e) P.ν (X v) (direction w))
      (Cycle.signal (GraphInputs.H F B₂ v e) P.ν (X v) (direction w))
    have hp : 0 ≤ Path.scale n := by unfold Path.scale; positivity
    linarith only [hv.trans (hu _ _ hh), u.level _ _ hh,
      le_mul_of_one_le_left hp hs.log]
  · intro e η hh
    have hv := ((he _ _ hh).2.length_sub (x := X v) u.x).trans hs.length
    linarith only [u.hx _ _ hh, (abs_le.mp hv).2]

end GraphClustering.GraphApprox
end
