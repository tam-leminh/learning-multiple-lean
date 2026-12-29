module

public import NetProbability
public import NetFitJoint
public import CycleScaleScores
public import CycleDiagUniform
public import ProbeTune

/-! The matrix for each study uses its own degree estimate. Its profile
for scoring is evaluated at the common first estimate. A reference
entry is also allowed to be the generating triple at the actual law. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GraphInputs

open Degree LocalLaw PairTest CandidateNet Inference Real Matrix
open scoped RealInnerProductSpace Classical

variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {η ξ θ : Param ℓ} {P : Population ℓ}
  {δ R τ B B₁ B₂ C D c A K b l : ℝ} {e f : Triple ℓ} {v : Vertex n ℓ} {w : Fin p → ℝ}

def cut (B₁ B₂ : ℝ) : ℝ := (B₁+B₂)/2

def floorNorm (F : Classes ℓ) : ℝ := exp (-(F.R+1))/4

def rawMatrix (F : Classes ℓ) (B₂ : ℝ) (g : Graph n) (a : Fin n → Fin ℓ)
    (e : Triple ℓ) : Path.Mat n :=
  let θ := CandidateNet.fit F g
  Path.raw (Path.fromGraph θ g a) (Path.Basis.walkCutoff n B₂) (Path.fromTriple θ e)

def matrix (F : Classes ℓ) (B₂ : ℝ) (g : Graph n) (a : Fin n → Fin ℓ)
    (e : Triple ℓ) : Path.Mat n :=
  Path.normalized (rawMatrix F B₂ g a e)

def direction (w : Fin p → ℝ) : Fin p → ℝ := fun i => w i / √p

def image (η : Param ℓ) (e : Triple ℓ) : Path.Space :=
  Path.profile (Path.vector η (Path.fromTriple η e))

def affinity (P : Population ℓ) (ξ : Param ℓ) (e : Triple ℓ) : ℝ :=
  ⟪image P.η P.triple, image ξ e⟫

def Entry (F : Classes ℓ) (B₁ : ℝ) (P : Population ℓ) (ξ η : Param ℓ) (e : Triple ℓ) : Prop :=
  (η = P.η ∧ e = P.triple) ∨ (η = ξ ∧ Valid ξ (F.weak/2) F.strong B₁ e)

def H (F : Classes ℓ) (B₂ : ℝ) (v : Vertex n ℓ) (e : Triple ℓ) :=
  matrix F B₂ v.1.2.1 v.1.2.2 e

def X (v : Vertex n ℓ) := Path.vertexSignal v.1.1 v.2

def Good (F : Classes ℓ) (B₁ B₂ D c C : ℝ) (P : Population ℓ) : Set (Vertex n ℓ) :=
  Path.Basis.walkJointSuccess P (CandidateNet.fit F) (cut B₁ B₂) B₂ 4 (floorNorm F) D c C

/-- Equation (17) and the deterministic inequalities used in the diagram
bound. The same constant works for every entry from every scale. -/
structure Control (F : Classes ℓ) (B₁ B₂ : ℝ) (P : Population ℓ) (ξ : Param ℓ)
    (v : Vertex n ℓ) (w : Fin p → ℝ) (l K : ℝ) : Prop where
  large : 1 ≤ K
  aspect : Cycle.Diag.Aspect (Fin n) (Fin p) K
  positive : ∀ e η, Entry F B₁ P ξ η e → 0 < Path.Z (rawMatrix F B₂ v.1.2.1 v.1.2.2 e)
  symm : ∀ e η, Entry F B₁ P ξ η e → (H F B₂ v e).IsSymm
  second : ∀ e η, Entry F B₁ P ξ η e → ((H F B₂ v e)^2).trace = (n:ℝ)
  fourth : ∀ e η, Entry F B₁ P ξ η e → ((H F B₂ v e)^4).trace ≤ K * n
  signal : ∀ e η, Entry F B₁ P ξ η e →
    |Cycle.signal (H F B₂ v e) P.ν (X v) (direction w) - √l * affinity P η e| ≤ K * Path.scale n
  mixed : ∀ e η f θ, Entry F B₁ P ξ η e → Entry F B₁ P ξ θ f →
    |Path.innerTrace (H F B₂ v e) (H F B₂ v f) - ⟪image η e, image θ f⟫| ≤ K * Path.scale n
  level : ∀ e η, Entry F B₁ P ξ η e →
    |Cycle.signal (H F B₂ v e) P.ν (X v) (direction w)| ≤ 1 + K * log n * Path.scale n
  nu : P.ν ≤ K
  x : √(X v ⬝ᵥ X v) ≤ K
  u : √(direction w ⬝ᵥ direction w) ≤ K
  hx : ∀ e η, Entry F B₁ P ξ η e →
    Path.length (H F B₂ v e *ᵥ X v) ≤ K * log n

def Control.data (h : Control F B₁ B₂ P ξ v w l K) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) : Cycle.ScaleData n p :=
  ⟨H F B₂ v e, H F B₂ v P.triple, X v, direction w, P.ν, P.strength.le,
    h.symm e ξ (.inr ⟨rfl,he⟩), h.symm P.triple P.η (.inl ⟨rfl,rfl⟩),
    h.second e ξ (.inr ⟨rfl,he⟩), h.second P.triple P.η (.inl ⟨rfl,rfl⟩)⟩

theorem Control.accurate (h : Control F B₁ B₂ P ξ v w l K) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) :
    (h.data e he).Accurate (affinity P ξ e) (√l) (K * Path.scale n) := by
  refine ⟨h.signal e ξ (.inr ⟨rfl,he⟩), ?_⟩
  rw [affinity, real_inner_comm]
  exact h.mixed e ξ _ _ (.inr ⟨rfl,he⟩) (.inl ⟨rfl,rfl⟩)

section Family

variable {vs : Fin m → Vertex n ℓ} {ws : Fin m → Fin p → ℝ}

def family (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) l K) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) : Fin m → Cycle.ScaleData n p :=
  fun i => (h i).data e he

theorem hyp (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) l K) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) (j r : ℕ) (i : Fin m × Bool) :
    Cycle.Diag.Hyp (4^j) K (log n) (Cycle.ScaleData.coordinates (4^r) (family h e he) i) := by
  rcases i with ⟨i, b⟩
  have hK := (h i).large
  have hK' := zero_le_one.trans hK
  have hl : 0 ≤ log n := Real.log_natCast_nonneg n
  have he' : Entry F B₁ P ξ ξ e := .inr ⟨rfl,he⟩
  have ht : Entry F B₁ P ξ P.η P.triple := .inl ⟨rfl,rfl⟩
  cases b
  · simp only [Cycle.ScaleData.coordinates, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rw [Fintype.card_fin]; exact (h i).second _ _ ht
    · rw [Fintype.card_fin]; exact (h i).fourth _ _ ht
    · exact hK'
    · simp [hK']
    · simp [hK']
    · simpa using mul_nonneg hK' hl
    · simp only [Cycle.Coordinate.level, Cycle.signal, zero_mul, abs_zero]
      positivity
    · intro k _
      simp only [Cycle.throughOrder]
      split <;> simp [hK,hK']
  · simp only [Cycle.ScaleData.coordinates, ↓reduceIte]
    constructor
    · rw [Fintype.card_fin]; exact (h i).second _ _ he'
    · rw [Fintype.card_fin]; exact (h i).fourth _ _ he'
    · exact (h i).nu
    · exact (h i).x
    · exact (h i).u
    · exact (h i).hx _ _ he'
    · rw [Fintype.card_fin, neg_div]; exact (h i).level _ _ he'
    · intro k _
      simpa using hK

end Family

end GraphClustering.GraphInputs
end
