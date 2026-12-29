module

public import ReferenceEdges
public import ReferenceFactorial

/-! Uniform control of the graph likelihood on the empirical event. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}
open GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Empirical
variable {P Q : Population ℓ} {x : Fin n → Label ℓ} {τ K L B : ℝ}


theorem quadratic {D t a z : ℝ} (hn : 0 < n) (hd : 0 < δ) (hD : δ ≤ D) (ht : |t| ≤ 1)
    (hz : |z| ≤ R*(K*√n)) :
    2*a - (a^2 + t*z^2)/(D*n) ≤ D*n + R^2*K^2/δ := by
  have hp := hd.trans_le hD
  have hh := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt (by positivity)] at hh
  have hu : z^2/(D*n) ≤ R^2*K^2/δ := by
    refine (div_le_div_of_nonneg_right hh (by positivity)).trans ?_
    rw [← mul_assoc, mul_div_mul_right _ _ (by positivity : (n:ℝ) ≠ 0)]
    gcongr
  refine le_trans ?_ (add_le_add_right hu (D*n))
  field_simp
  nlinarith only [sq_nonneg (a-D*n),mul_le_mul_of_nonneg_right (abs_le.mp ht).1 (sq_nonneg z)]

def edgeCost (δ R K L : ℝ) := (R^2*K^2/δ + R)/2 + L*R

theorem absent_bound (h : Regime P n R) (hd : 0 < δ) (hD : δ ≤ P.D)
    (hg : Path.Upper g) (hL : (count g:ℝ) ≤ L*n)
    (hz : |signalSum P x| ≤ R*(K*√n)) :
    exp (rateSum P.η x) * absent P.η P.τ x g ≤ exp (P.D*n/2 + edgeCost δ R K L) := by
  refine (absent_exp h x g).trans (exp_le_exp.mpr ?_)
  rw [omitted_sum,edgeCost]
  linarith only [half_sum P x,diagonal h x,present_cost h hg hL x,
    quadratic h.pos hd hD P.interaction.le (a := rateSum P.η x) hz]

def ratioCost (δ R K L : ℝ) := exp (1+edgeCost δ R K L+K^2/(2*δ))

theorem ratio_nonneg (h : Regime P n R) (hd : 0 < δ) (hD : δ ≤ P.D)
    (x : Fin n → Label ℓ) (g : Graph n) :
    0 ≤ ratio P.η P.τ x g := by
  have ha : 0 ≤ absent P.η P.τ x g := by
    refine prod_nonneg fun e _ => ?_
    split <;> linarith [(h.edge x e).2]
  have hp := hd.trans_le hD
  have hm := matchings_pos (count g)
  rw [ratio,P.mean_eq]
  positivity

theorem ratio_le [NeZero ℓ] (h : Regime P n R) (hd : 0 < δ) (hD : δ ≤ P.D)
    (hg : Path.Upper g) (hL : (size (degree g):ℝ) ≤ L*n)
    (hs : |(size (degree g):ℝ)-n*P.D| ≤ K*√n)
    (hz : |signalSum P x| ≤ R*(K*√n)) :
    ratio P.η P.τ x g ≤ ratioCost δ R K L := by
  have hc : 2*(count g:ℝ) = size (degree g) := by exact_mod_cast degree_order hg
  have hL' : (count g:ℝ) ≤ L*n := by linarith [Nat.cast_nonneg (α := ℝ) (count g)]
  have hu := absent_bound h hd hD hg hL' hz
  obtain ⟨δ₀,B₀,hδ,hη,_⟩ := P.common_box P
  have he := ENNReal.toReal_mono ENNReal.one_ne_top (normalizer_bounds hδ hη n).2
  rw [ENNReal.toReal_one] at he
  rw [ratio,P.mean_eq]
  rw [← hc] at hs
  have hp := hd.trans_le hD
  have hm := matchings_pos (count g)
  refine le_trans ?_ (matchings_window h.pos hd hD hs (C := edgeCost δ R K L))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ (normalizer P.η n).toReal * matchings (count g))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hm.le he) (exp_pos _).le

end GraphClustering.Reference
end
