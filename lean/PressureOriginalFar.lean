module

public import PressureOriginalMeshPair
public import PressureOriginalIntegralError

/-! Uniform exponential decay of the far-center term in Step 6 of the angular estimate. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real
open GraphClustering.PairCount.Original
open scoped ENNReal Classical
namespace GraphClustering.Pressure.Original

variable {δ K L d γ ω₀ q b R c ρ : ℝ} {n p l : ℕ} {μ : ℝ → ℝ}

/-- The cost and the number of possible overlaps together have sublinear log. -/
theorem far_prefactor (hδ : 0 < δ) (hK : 0 < K) (hL : 0 < L) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ {l : ℕ}, (l:ℝ) ≤ L*n →
      farCost δ K l * ((l:ℝ)+1) ≤ exp (c*n) := by
  let A := (12/(PairCount.share δ/4))^3
  have hA : 0 < A := by
    have := PairCount.share_pos hδ
    unfold A
    positivity
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((A+(2*K+2)*√L)/c))] with n hn hu
  intro l hl
  have hs : 1 ≤ √(n:ℝ) := by
    simpa using sqrt_le_sqrt (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have hcard : (l:ℝ)+1 ≤ exp (2*√l) := by
    rw [two_mul,exp_add,← sq]
    have he := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (√l)) 2
    exact le_trans (by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) l),sqrt_nonneg (l:ℝ)]) he
  have hA' : A ≤ exp A := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  change A * exp (2*K*√l) * ((l:ℝ)+1) ≤ _
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hA' (exp_pos _).le)
    hcard (by positivity) (by positivity))
  rw [← exp_add,← exp_add,exp_le_exp]
  have hb := (div_le_iff₀ hc).mp (show (A+(2*K+2)*√L)/c ≤ √n from hu)
  calc
    _ = A + (2*K+2)*√l := by ring
    _ ≤ A * √n + (2*K+2)*√(L*n) := by
      exact add_le_add (le_mul_of_one_le_right hA.le hs)
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) (by positivity))
    _ = (A + (2*K+2)*√L)*√n := by rw [Real.sqrt_mul hL.le]; ring
    _ ≤ (√n*c)*√n := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = c*n := by rw [mul_comm _ c,mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The loss kept from the square applies at small angles. At larger angles
the quartic part of the angular density alone gives exponential decay. -/
def farRate (K γ q : ℝ) := min ((γ/2)*q^2) ((1/K)*(q/K)^4/8)

theorem farRate_pos (hK : 0 < K) (hγ : 0 < γ) (hq : 0 < q) :
    0 < farRate K γ q := by
  unfold farRate
  exact lt_min (by positivity) (by positivity)

theorem far_exponent {y : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hq : 0 < q)
    (hp : (n:ℝ)/K ≤ p) (hb : |b| ≤ K*|R|) (hy : 2*q ≤ y) :
    -(γ/2)*n*(|b|-y)^2 - (p:ℝ)*R^4/8 ≤ -farRate K γ q*n := by
  have hs : 0 ≤ γ/2*n*(|b|-y)^2 := by positivity
  have ht : 0 ≤ (p:ℝ)*R^4/8 := by positivity
  rcases le_or_gt |b| q with h|h
  · have hu : q^2 ≤ (|b|-y)^2 := by
      rw [← neg_sq (|b|-y)]
      exact pow_le_pow_left₀ hq.le (by linarith) 2
    have hv : farRate K γ q * n ≤ γ/2*n*(|b|-y)^2 := by
      unfold farRate
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    linarith only [ht,hv]
  · have hu : q/K ≤ |R| := (div_le_iff₀ hK).mpr (by rw [mul_comm]; exact h.le.trans hb)
    have hv : farRate K γ q * n ≤ (p:ℝ)*R^4/8 := by
      unfold farRate
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)).trans ?_
      calc
        _ = (n:ℝ)/K*(q/K)^4/8 := by ring
        _ ≤ (p:ℝ)*|R|^4/8 := by gcongr
        _ = _ := by rw [Even.pow_abs (by decide : Even 4)]
    linarith only [hs,hv]

/-- Exponential decay with constants chosen before the population, field, angle
and degree sequence. Only the lower bound on μ at the far fields is required. -/
theorem far_tail (hδ : 0 < δ) (hK : 0 < K) (hL : 0 < L)
    (hd : 0 < d) (hγ : 0 < γ) (hw : 0 < ω₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {p l : ℕ} {ρ b R : ℝ} {μ : ℝ → ℝ},
      δ ≤ ρ → ρ ≤ 1-δ → 0 < l → (l:ℝ) ≤ L*n → (n:ℝ)/K ≤ p → |b| ≤ K*|R| →
      (∀ h ∈ farCenters ρ ω₀ l, d*|h| ≤ μ |h|) →
      farCost δ K l * (∑ h ∈ farCenters ρ ω₀ l,
        exp (-(γ/2)*n*(|b|-μ |h|)^2 - (p:ℝ)*R^4/8)) ≤ exp (-c*n) := by
  let q := d*(δ*ω₀/2)/2
  let c := farRate K γ q / 2
  have hq : 0 < q := by unfold q; positivity
  have hc : 0 < c := half_pos (farRate_pos hK hγ hq)
  refine ⟨c,hc,?_⟩
  filter_upwards [far_prefactor hδ hK hL hc] with n hn
  intro p l ρ b R μ hr hr' hl hsize hp hb hμ
  have hpoint (h : ℝ) (hh : h ∈ farCenters ρ ω₀ l) :
      exp (-(γ/2)*n*(|b|-μ |h|)^2 - (p:ℝ)*R^4/8) ≤ exp (-farRate K γ q*n) := by
    apply Real.exp_le_exp.mpr
    apply far_exponent hK hγ hq hp hb
    refine le_trans ?_ (hμ h hh)
    have hlow := (farCenters_bounds hδ hr hr' hw hl hh).1
    unfold q
    linarith only [mul_le_mul_of_nonneg_left hlow hd.le]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hpoint) (farCost_pos hδ K l).le)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have hcard : ((farCenters ρ ω₀ l).card : ℝ) ≤ (l:ℝ)+1 := by
    exact_mod_cast farCenters_card ρ ω₀ l
  have hpref := (mul_le_mul_of_nonneg_left hcard (farCost_pos hδ K l).le).trans (hn hsize)
  apply le_trans (mul_le_mul_of_nonneg_right hpref (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by unfold c; ring))

/-- The field-error analogue for the finite sum, in the same codomain as
the conditional expectation over the second marks and signs. -/
theorem far_error_sum {C : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hL : 0 < L)
    (hd : 0 < d) (hγ : 0 < γ) (hw : 0 < ω₀) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {p l : ℕ} {ρ b R : ℝ} {μ : ℝ → ℝ} {U E : ℝ} {f : ℝ → ℝ≥0∞},
      δ ≤ ρ → ρ ≤ 1-δ → 0 < l → (l:ℝ) ≤ L*n → (n:ℝ)/K ≤ p → |b| ≤ K*|R| →
      (∀ h ∈ farCenters ρ ω₀ l, d*|h| ≤ μ |h|) → n*b^2 ≤ U →
      (∀ h ∈ farCenters ρ ω₀ l, f h ≤ ENNReal.ofReal
        (exp (E + C*√n*(h^2+b^2) - γ*n*(|b|-μ |h|)^2 - (p:ℝ)*R^4/8))) →
      ENNReal.ofReal (farCost δ K l) * (∑ h ∈ farCenters ρ ω₀ l, f h) ≤
        ENNReal.ofReal (exp (E + lossScale C d * U / √n - c*n)) := by
  obtain ⟨c,hc,hs⟩ := far_tail hδ hK hL hd hγ hw
  refine ⟨c,hc,?_⟩
  filter_upwards [hs,lossScale_eventually hγ C d,eventually_gt_atTop 0] with n ht hn hn'
  intro p l ρ b R μ U E f hr hr' hl hsize hp hb hμ hU hf
  let A := exp (E + lossScale C d * U / √n)
  let g (h : ℝ) := exp (-(γ/2)*n*(|b|-μ |h|)^2 - (p:ℝ)*R^4/8)
  have hA : 0 ≤ A := (exp_pos _).le
  have hg (h : ℝ) : 0 ≤ g h := (exp_pos _).le
  have he (h : ℝ) (hh : h ∈ farCenters ρ ω₀ l) :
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

end GraphClustering.Pressure.Original
end
