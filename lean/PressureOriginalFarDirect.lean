module

public import PressureOriginalFar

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
theorem far_prefactor_sqrt (hδ : 0 < δ) (hK : 0 < K) (hL : 0 < L)  :
    ∀ {n l : ℕ}, 1 ≤ n → (l:ℝ) ≤ L*n →
      farCost δ K l * ((l:ℝ)+1) ≤ exp (((12/(PairCount.share δ/4))^3+(2*K+2)*√L)*√n) := by
  let A := (12/(PairCount.share δ/4))^3
  have hA : 0 < A := by
    have := PairCount.share_pos hδ
    unfold A
    positivity
  intro n l hn hl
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
  calc
    _ = A + (2*K+2)*√l := by ring
    _ ≤ A * √n + (2*K+2)*√(L*n) := by
      exact add_le_add (le_mul_of_one_le_right hA.le hs)
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) (by positivity))
    _ = (A + (2*K+2)*√L)*√n := by rw [Real.sqrt_mul hL.le]; ring

/-- Absorb the entire far prefactor in the quadratic field error. This keeps
the full angular quartic even for levels above one. -/
theorem far_error_sum_direct {C : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hL : 0 < L)
    (hd : 0 < d) (hγ : 0 < γ) (hw : 0 < ω₀) (hC : 0 ≤ C) :
    ∃ W : ℝ, lossScale C d ≤ W ∧ 0 < W ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {l : ℕ} {ρ b : ℝ} {μ : ℝ → ℝ} {U E : ℝ} {f : ℝ → ℝ≥0∞},
      δ ≤ ρ → ρ ≤ 1-δ → 0 < l → (l:ℝ) ≤ L*n →
      (∀ h ∈ farCenters ρ ω₀ l, d*|h| ≤ μ |h|) → n*b^2 ≤ U →
      (∀ h ∈ farCenters ρ ω₀ l, f h ≤ ENNReal.ofReal
        (exp (E + C*√n*(h^2+b^2) - γ*n*(|b|-μ |h|)^2))) →
      ENNReal.ofReal (farCost δ K l) * (∑ h ∈ farCenters ρ ω₀ l, f h) ≤
        ENNReal.ofReal (exp (E + W * U / √n)) := by
  let A := (12/(PairCount.share δ/4))^3+(2*K+2)*√L
  let q := δ*ω₀/2
  let B := C + A/q^2
  have ha : 0 < A := by have := PairCount.share_pos hδ; unfold A; positivity
  have hq : 0 < q := by unfold q; positivity
  have hb : 0 < B := by unfold B; positivity
  have hcb : C ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨lossScale B d,by unfold lossScale; gcongr,by unfold lossScale; positivity,?_⟩
  filter_upwards [lossScale_eventually hγ B d,eventually_gt_atTop 0] with n hn hn'
  intro l ρ b μ U E f hr hr' hl hsize hμ hU hf
  let Z := E + lossScale B d * U / √n
  have he (h : ℝ) (hh : h ∈ farCenters ρ ω₀ l) :
      f h ≤ ENNReal.ofReal (exp (Z - A*√n)) := by
    refine (hf h hh).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hh' : q^2 ≤ h^2+b^2 := by
      have ht := pow_le_pow_left₀ hq.le (farCenters_bounds hδ hr hr' hw hl hh).1 2
      rw [sq_abs] at ht
      exact ht.trans (le_add_of_nonneg_right (sq_nonneg _))
    have hx : A ≤ A/q^2*(h^2+b^2) :=
      (div_mul_cancel₀ A (by positivity : q^2 ≠ 0)).symm.le.trans
        (mul_le_mul_of_nonneg_left hh' (by positivity))
    have hu : n*|b|^2 ≤ U := by simpa only [sq_abs] using hU
    have ht := field_absorb hd hb.le (hμ h hh) hn hn' hu
    rw [sq_abs] at ht
    unfold Z
    unfold B at ht ⊢
    linarith only [ht,mul_le_mul_of_nonneg_right hx (sqrt_nonneg (n:ℝ)),
      show 0 ≤ γ*n*(|b|-μ |h|)^2 by positivity]
  refine (mul_le_mul_right (sum_le_sum he) (ENNReal.ofReal (farCost δ K l))).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (exp_pos _).le),
    ← ENNReal.ofReal_mul (farCost_pos hδ K l).le,sum_const,nsmul_eq_mul,← mul_assoc]
  have hcard : ((farCenters ρ ω₀ l).card : ℝ) ≤ (l:ℝ)+1 := by
    exact_mod_cast farCenters_card ρ ω₀ l
  have ht := (mul_le_mul_of_nonneg_left hcard (farCost_pos hδ K l).le).trans
    (far_prefactor_sqrt hδ hK hL hn' hsize)
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq ?_
  change exp (A*√n) * exp (Z - A*√n) = exp Z
  rw [← exp_add,add_sub_cancel]

end GraphClustering.Pressure.Original
end
