module

public import PressureOriginalFar
public import PressurePaperMeshFar

/-! The decay rate for distant centers depends only on the angular and field constants. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real
open scoped ENNReal Topology Classical
namespace GraphClustering.Pressure.Paper

open Finset
open GraphClustering.PairCount.Original (farCenters farCenters_bounds farCenters_card)
open GraphClustering.PairCount.Paper (farCost farCost_pos)
open GraphClustering.Pressure.Original
  (farRate farRate_pos far_exponent tanh_pos lossScale field_absorb lossScale_eventually)

variable {δ B K L d γ c : ℝ}


def rate (δ B d₀ γ : ℝ) :=
  farRate B γ (d₀*(δ*tanh (1/2)/2)/2)/2

theorem rate_pos (hδ : 0 < δ) (hB : 0 < B) (hd : 0 < d) (hγ : 0 < γ) :
    0 < rate δ B d γ := by
  have hw : 0 < tanh (1/2) := tanh_pos (by norm_num)
  exact half_pos (farRate_pos hB hγ (by positivity))

/-- The factor for sign balancing and the number of possible overlaps are
absorbed at any prescribed positive exponential rate. -/
theorem far_prefactor (δ : ℝ) (hK : 0 < K) (hL : 0 < L) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ {l : ℕ}, (l:ℝ) ≤ L*n →
      farCost δ K l * ((l:ℝ)+1) ≤ exp (c*n) := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((9+2*K)*√L/c))] with n hu
  intro l hl
  have hcard : (l:ℝ)+1 ≤ exp (2*√l) := by
    rw [two_mul,exp_add,← sq]
    have he := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (√l)) 2
    exact le_trans (by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) l),sqrt_nonneg (l:ℝ)]) he
  unfold farCost
  apply le_trans (mul_le_mul_of_nonneg_left hcard (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  have hb := (div_le_iff₀ hc).mp (show (9+2*K)*√L/c ≤ √n from hu)
  calc
    _ = (9+2*K)*√l := by ring
    _ ≤ (9+2*K)*√(L*n) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) (by positivity)
    _ = ((9+2*K)*√L)*√n := by rw [Real.sqrt_mul hL.le,mul_assoc]
    _ ≤ (√n*c)*√n := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = c*n := by rw [mul_comm _ c,mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Exponential decay with constants chosen before the population, field, angle
and degree sequence. Only the lower bound on μ at the far fields is required. -/
theorem far_tail (hδ : 0 < δ) (hB : 0 < B) (hK : 0 < K) (hL : 0 < L)
    (hd : 0 < d) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ {p l : ℕ} {ρ b R : ℝ} {μ : ℝ → ℝ},
      δ ≤ ρ → ρ ≤ 1-δ → 0 < l → (l:ℝ) ≤ L*n → (n:ℝ)/B ≤ p → |b| ≤ B*|R| →
      (∀ h ∈ farCenters ρ (tanh (1/2)) l, d*|h| ≤ μ |h|) →
      farCost δ K l * (∑ h ∈ farCenters ρ (tanh (1/2)) l,
        exp (-(γ/2)*n*(|b|-μ |h|)^2 - (p:ℝ)*R^4/8)) ≤ exp (-rate δ B d γ*n) := by
  have hw : 0 < tanh (1/2) := tanh_pos (by norm_num)
  let q := d*(δ*tanh (1/2)/2)/2
  have hq : 0 < q := by unfold q; positivity
  filter_upwards [far_prefactor δ hK hL (rate_pos hδ hB hd hγ)] with n hn
  intro p l ρ b R μ hr hr' hl hsize hp hb hμ
  have hpoint (h : ℝ) (hh : h ∈ farCenters ρ (tanh (1/2)) l) :
      exp (-(γ/2)*n*(|b|-μ |h|)^2 - (p:ℝ)*R^4/8) ≤ exp (-farRate B γ q*n) := by
    apply Real.exp_le_exp.mpr
    apply far_exponent hB hγ hq hp hb
    refine le_trans ?_ (hμ h hh)
    have hlow := (farCenters_bounds hδ hr hr' hw hl hh).1
    unfold q
    linarith only [mul_le_mul_of_nonneg_left hlow hd.le]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hpoint) (farCost_pos hδ K l).le)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have hcard : ((farCenters ρ (tanh (1/2)) l).card : ℝ) ≤ (l:ℝ)+1 := by
    exact_mod_cast farCenters_card ρ (tanh (1/2)) l
  have hpref := (mul_le_mul_of_nonneg_left hcard (farCost_pos hδ K l).le).trans (hn hsize)
  apply le_trans (mul_le_mul_of_nonneg_right hpref (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by unfold rate q; ring))

/-- The field-error analogue for the finite sum, in the same codomain as
the conditional expectation over the second marks and signs. -/
theorem far_error_sum {C : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hK : 0 < K) (hL : 0 < L)
    (hd : 0 < d) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {p l : ℕ} {ρ b R : ℝ} {μ : ℝ → ℝ} {U E : ℝ} {f : ℝ → ℝ≥0∞},
      δ ≤ ρ → ρ ≤ 1-δ → 0 < l → (l:ℝ) ≤ L*n → (n:ℝ)/B ≤ p → |b| ≤ B*|R| →
      (∀ h ∈ farCenters ρ (tanh (1/2)) l, d*|h| ≤ μ |h|) → n*b^2 ≤ U →
      (∀ h ∈ farCenters ρ (tanh (1/2)) l, f h ≤ ENNReal.ofReal
        (exp (E + C*√n*(h^2+b^2) - γ*n*(|b|-μ |h|)^2 - (p:ℝ)*R^4/8))) →
      ENNReal.ofReal (farCost δ K l) * (∑ h ∈ farCenters ρ (tanh (1/2)) l, f h) ≤
        ENNReal.ofReal (exp (E + lossScale C d * U / √n - rate δ B d γ*n)) := by
  filter_upwards [far_tail hδ hB hK hL hd hγ,lossScale_eventually hγ C d,eventually_gt_atTop 0] with n ht hn hn'
  intro p l ρ b R μ U E f hr hr' hl hsize hp hb hμ hU hf
  let A := exp (E + lossScale C d * U / √n)
  let g (h : ℝ) := exp (-(γ/2)*n*(|b|-μ |h|)^2 - (p:ℝ)*R^4/8)
  have hA : 0 ≤ A := (exp_pos _).le
  have hg (h : ℝ) : 0 ≤ g h := (exp_pos _).le
  have he (h : ℝ) (hh : h ∈ farCenters ρ (tanh (1/2)) l) :
      f h ≤ ENNReal.ofReal (A * g h) := by
    have hU' : n*|b|^2 ≤ U := by simpa only [sq_abs] using hU
    have ha := field_absorb hd hC (hμ h hh) hn hn' hU'
    rw [sq_abs] at ha
    refine (hf h hh).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold A g
    rw [← exp_add,exp_le_exp]
    linarith only [ha]
  refine (mul_le_mul_right (sum_le_sum he) (ENNReal.ofReal (farCost δ K l))).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hA (hg i)),
    ← ENNReal.ofReal_mul (farCost_pos hδ K l).le,← mul_sum,mul_left_comm]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_left (ht hr hr' hl hsize hp hb hμ) hA)
  unfold A
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end GraphClustering.Pressure.Paper
end
