module

public import CubeSmooth

/-! Recovery of the free coordinates from the conditional moments and interaction. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given}
variable (P : Population ℓ)

def readout (e : Triple ℓ) : Fin 3 → ℝ :=
  ![e.2.2 - P.τ, strength P e - strength P (star P), expect P e.2.1 - rStar]

def decode (i j : Fin ℓ) (g : Given) (e : Triple ℓ) : Point i j g
  | .inl _ => tilted P e.1 - 1
  | .inr (.inl (false,k)) => e.1 k.val - 1
  | .inr (.inl (true,k)) => e.2.1 k.val - rStar
  | .inr (.inr k) => readout P e k.val

theorem decode_triple (hij : i < j) {x : Point i j g} (hx : Regular P x) :
    decode P i j g (triple P x) = x := by
  have he : readout P (triple P x) = delta x := by
    funext k
    have hv := (Regular.eq P hx).1
    fin_cases k
    · simp [readout, triple, interaction]
    · simp [readout,hv,level]
    · simp [readout,triple,expect_r]
  funext a
  rcases a with ⟨_⟩ | (⟨(_|_),k⟩ | k)
  · exact cov_q P hij x
  · simp [decode,triple,q,base_mid,axis_mid]
  · simp [decode,triple,r,base_mid,axis_mid]
  · change readout P (triple P x) k.val = _
    rw [he,delta,dite_eq_left k.property]

theorem smooth_decode [NeZero ℓ] (ht : P.τ ≠ 0) (hb : P.B < 1) :
    ContDiffAt ℝ ∞ (decode P i j g) (star P) := by
  have h := smooth_strength P (star P) (P.graph_level.trans_lt hb) (star_pos P ht hb)
  have hr : ContDiffAt ℝ ∞ (readout P) (star P) := by
    apply contDiffAt_pi.mpr
    intro k
    fin_cases k <;> simp [readout, expect] <;> fun_prop
  apply contDiffAt_pi.mpr
  intro k
  rcases k with _ | (⟨(_|_),u⟩ | u)
  · simp only [decode, tilted]
    fun_prop
  · simp only [decode]; fun_prop
  · simp only [decode]; fun_prop
  · exact contDiffAt_pi.mp hr _

theorem triple_inverse [NeZero ℓ] (hij : i < j) (ht : P.τ ≠ 0) (hb : P.B < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ S ∈ 𝓝 (0 : Point i j g), ∀ x ∈ S, ∀ y ∈ S,
    dist x y ≤ C * dist (triple P x) (triple P y) := by
  have h := regular_zero (g := g) P hij ht hb
  obtain ⟨K,U,hU,hK⟩ :=
    ((smooth_decode (i := i) (j := j) (g := g) P ht hb).of_le
      (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  rw [← triple_zero (i := i) (j := j) (g := g) P ht hb] at hU
  refine ⟨K+1,by positivity,{x | Regular P x} ∩ triple P ⁻¹' U,
    inter_mem (regular_nhds P h) ((smooth_triple P h).continuousAt.preimage_mem_nhds hU),?_⟩
  intro x hx y hy
  have hu := hK.dist_le_mul _ hx.2 _ hy.2
  rw [decode_triple P hij hx.1,decode_triple P hij hy.1] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

end GraphClustering.Cube
end
