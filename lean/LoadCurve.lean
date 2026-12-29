module

public import IntervalScale
public import NetGrid
public import InferenceClass

/-! The common-information subcritical segment of Lemma 13. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open GraphClustering.Cube GraphClustering.Interval GraphClustering.Inference
open scoped ContDiff

variable {ℓ : ℕ}

abbrev Cell (ℓ : ℕ) := Fin ℓ → Fin 3 → ℝ

/-- Fixed graph parameters and strength, with continuous loading laws
specialized to the three atoms of the local construction. -/
structure Realizes (P Q : Population ℓ) (a : Cell ℓ) : Prop where
  eta : Q.η = P.η
  tau : Q.τ = P.τ
  nu : Q.ν = P.ν
  atoms : ∀ i, Q.b i = ∑ j : Fin 3, ENNReal.ofReal (a i j) • Measure.dirac (j.val : ℝ)

/-- On an enlarged parameter interval the atom probabilities have slack
below the inflated mass u. -/
structure Cells (r u : ℝ) (a : ℝ → Cell ℓ) : Prop where
  radius : 0 < r
  smooth : ∀ t ∈ Set.Icc (-2*r) (2*r), ∀ i j, ContDiffAt ℝ ∞ (fun x => a x i j) t
  pos : ∀ t ∈ Set.Icc (-2*r) (2*r), ∀ i j, 0 < a t i j
  small : ∀ t ∈ Set.Icc (-2*r) (2*r), ∀ i j, a t i j < u
  total : ∀ t ∈ Set.Icc (-2*r) (2*r), ∀ i, ∑ j, a t i j = 1

/-- The centre of the inflation argument uses the independent law and
the subcritical strength selected by the given level. -/
def Calibrated (P : Population ℓ) :=
  P.τ ≠ 0 ∧ P.B < 1 ∧
  P.ν^2 * (1 + P.D * P.τ^2 / (1 - P.B) * (rStar^2)^2) < 1

theorem curve [NeZero ℓ] (F : Classes ℓ) {l : ℝ} (hl : 0 < l) (hl' : l < 1) :
    ∃ P : Population ℓ, Calibrated P ∧ ∀ u : ℝ, 1/3 < u →
      ∃ (r c : ℝ) (a : ℝ → Cell ℓ) (Q : ℝ → Population ℓ), Cells r u a ∧
        ∀ t ∈ Set.Icc (-2*r) (2*r), Realizes P (Q t) (a t) ∧ Q t ∈ F.atLevel l ∧
          (Q t).covariance = c-t ∧
          ∀ g, CandidateNet.supplied g (Q t) =
            ⟨if g 0 then P.τ else 0, if g 1 then P.ν else 0, if g 2 then rStar else 0⟩ := by
  have hsize := F.size
  let i : Fin ℓ := ⟨0,by omega⟩
  let j : Fin ℓ := ⟨1,by omega⟩
  have hij : i < j := by show (0:ℕ) < 1; decide
  obtain ⟨E,he⟩ := F.nonempty
  obtain ⟨W,hw,hlo,hhi,hb⟩ := F.interior he
  have hlow := F.weak_pos.trans_le (F.start E he)
  have ht := abs_pos.mp (hlow.trans hlo)
  have hf := star_pos W ht hb
  let P : Population ℓ := {W with
    ν := multiplier l * strength W (star W)
    strength := mul_pos (multiplier_pos l) (inv_pos.mpr (Real.sqrt_pos.mpr hf)) }
  refine ⟨P,⟨ht,hb,?_⟩,fun u hu => ?_⟩
  · have hid : 1 + P.D * P.τ ^ 2 / (1 - P.B) * (rStar ^ 2) ^ 2 = phiVal W (star W) := by
      rw [star_value, factor, show cg W.η * W.τ^2 = W.B from W.graph_level]
      rfl
    rw [hid]
    change (multiplier l * (√(phiVal W (star W)))⁻¹)^2 * _ < _
    rw [mul_pow,inv_pow,sq_sqrt hf.le,mul_assoc,inv_mul_cancel₀ hf.ne',mul_one,
      multiplier,ite_eq_left hl,sq_sqrt hl.le]
    exact hl'
  let U : Set (Coords ℓ) := {q | ∀ i j, q.1 i j < u}
  have hU : U ∈ 𝓝 (independent W) := by
    change ∀ᶠ q in 𝓝 (independent W), ∀ k b, q.1 k b < u
    refine eventually_all.mpr fun k => eventually_all.mpr fun b => ?_
    have h : ContinuousAt (fun q : Coords ℓ => q.1 k b) (independent W) := by fun_prop
    exact h.eventually (gt_mem_nhds hu)
  obtain ⟨z,R,K,h⟩ := region hij (fun _ => true) hlow hlo hhi
    ((F.stop E he).trans_lt F.strong_lt) hb hU
  let x := fun t : ℝ => fun k => z k - t
  have hx (t : ℝ) (ht : t ∈ Set.Icc (-2*(R/2)) (2*(R/2))) : x t ∈ cube z R := by
    apply mem_box.mpr
    intro k
    change |z k - t - z k| ≤ R
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨R/2,z Cube.first,fun t => (coords W (x t)).1,fun t => h.pop l (x t),
    ⟨half_pos h.radius,?_,?_,?_,?_⟩,?_⟩
  · intro t ht k b
    have hs := (h.member _ (hx t ht)).smooth
    have hd : ContDiffAt ℝ ∞ x t := by unfold x; fun_prop
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (hs.comp t hd).fst k) b
  · intro t ht
    exact (h.member _ (hx t ht)).positive
  · intro t ht
    exact (h.member _ (hx t ht)).inside
  · intro t _ k
    exact prob_total _ _
  intro t hmem
  have hm := h.member _ (hx t hmem)
  have hm' := h.member _ (h.inside_mem (x t))
  have hτ : (h.pop l (x t)).τ = P.τ := hm'.tau_fixed rfl
  have hν : (h.pop l (x t)).ν = P.ν :=
    congrArg (multiplier l * ·) (hm'.nu_fixed rfl)
  refine ⟨⟨rfl,hτ,hν,?_⟩,⟨?_,?_,h.signal hl _⟩,h.target (hx t hmem) l,?_⟩
  · intro k
    change (h.base (x t)).b k = _
    rw [h.base_eq (hx t hmem)]
    rfl
  · rw [h.eta,hw]
    exact he
  · rw [h.eta,hw,hτ]
    exact ⟨hlo.le,hhi.le⟩
  intro g
  unfold CandidateNet.supplied
  have hroot : CandidateNet.root (h.pop l (x t)).η (h.pop l (x t)).triple = rStar :=
    hm'.root_fixed rfl
  rw [hτ,hν,hroot]

end GraphClustering.LoadingPath
end
