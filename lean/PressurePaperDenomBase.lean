module

public import PressureOriginalPairAtoms

/-! The three binomial probabilities in the denominator of the pairing
calculation. Zero-sized groups contribute probability one. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ} {K ω₀ : ℝ} {N : State Color}

/-- Probability of a positive signs and b negative signs under fair sampling. -/
def fair (a b : ℕ) := ((a+b).choose a : ℝ) * (1/2:ℝ)^(a+b)

/-- Binary divergence from equal weights, scaled by the group size. -/
def binCost (a b : ℕ) :=
  a*log (2*(a:ℝ)/(a+b)) + b*log (2*(b:ℝ)/(a+b))

theorem fair_formula (a b : ℕ) :
    fair a b = ((a+b).factorial:ℝ)/(a.factorial*b.factorial) * (1/2:ℝ)^(a+b) := by
  have he := Nat.choose_mul_factorial_mul_factorial (show a ≤ a+b by omega)
  rw [Nat.add_sub_cancel_left] at he
  have ht : ((a+b).choose a : ℝ) * a.factorial * b.factorial = (a+b).factorial := by
    exact_mod_cast he
  rw [fair, ← ht]
  field_simp

theorem fair_pos (a b : ℕ) : 0 < fair a b := by
  rw [fair_formula]
  positivity

private theorem exp_scaled (a b : ℕ) :
    exp (a*log (2*(a:ℝ)/(a+b))) = (2*(a:ℝ)/(a+b))^a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [Real.exp_natCast_mul,Real.exp_log (by positivity)]

theorem fair_stirling (a b : ℕ) :
    fair a b * exp (binCost a b) = correction (a+b) / (correction a * correction b) := by
  have h₀ (n : ℕ) : 0 < (n:ℝ)^n := by
    cases n
    · norm_num
    · positivity
  rw [binCost, exp_add, exp_scaled, add_comm (a:ℝ), exp_scaled b a, fair_formula]
  rw [correction,correction,correction,Nat.cast_add,Real.exp_add]
  have ha := h₀ a
  have hb := h₀ b
  have hn : 0 < ((a:ℝ)+b)^(a+b) := by simpa using h₀ (a+b)
  simp only [div_pow,mul_pow,one_pow,add_comm (b:ℝ)]
  rw [← mul_div_mul_comm ((2:ℝ)^a * (a:ℝ)^a),← pow_add,
    mul_mul_mul_comm ((2:ℝ)^a) _ ((2:ℝ)^b),← pow_add]
  field_simp

/-- For spin sign s, the cells have colors (true,s) and (false,!s). -/
def spinSize (N : State Color) (s : Bool) := N (true,s) + N (false,!s)

theorem spinSize_total (hN : ∑ i, N i = l) :
    spinSize N true + spinSize N false = l := by
  simp [Color,Fintype.sum_prod_type] at hN
  simp [spinSize]
  omega

theorem spinSize_exact (hl : 0 < l) (hN : ∑ i, N i = l) (s : Bool) :
    2*(spinSize N s:ℝ)/l = 1 + bit s * avg (emp l N) spin := by
  have he := congrArg (fun n : ℕ => (n:ℝ)) hN
  simp [Color,Fintype.sum_prod_type] at he
  cases s <;> simp [spinSize,avg,Color,Fintype.sum_prod_type,emp,spin,bit] <;>
    field_simp <;> linarith only [he]

theorem spinSize_departure (hl : 0 < l) (s : Bool) :
    (N (true,s):ℝ) - (spinSize N s:ℝ)/2 =
      (l:ℝ) * (avg (emp l N) (fun i => bit i.1) +
        bit s * avg (emp l N) (fun i => bit i.2)) / 4 := by
  cases s <;> simp [spinSize,avg,Color,Fintype.sum_prod_type,emp,bit] <;>
    field_simp <;> ring

theorem spinSize_departure_hist (f : I → Color) (s : Bool) :
    (hist f (true,s):ℝ) - (spinSize (hist f) s:ℝ)/2 =
      ((∑ i, bit (f i).1) + bit s * (∑ i, bit (f i).2)) / 4 := by
  rw [hist_add f (fun i => bit i.1),hist_add f (fun i => bit i.2)]
  cases s <;> simp [spinSize,Color,Fintype.sum_prod_type,bit] <;> ring

theorem spinSize_departure_le (hl : 0 < l) (hb : Balanced (emp l N) (K/√l)) (s : Bool) :
    |(N (true,s):ℝ) - (spinSize N s:ℝ)/2| ≤ K*√l/2 := by
  rw [spinSize_departure hl, abs_div, abs_mul,Nat.abs_cast, abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hh := abs_add_le (avg (emp l N) (fun i => bit i.1))
    (bit s * avg (emp l N) (fun i => bit i.2))
  rw [abs_mul,abs_bit,one_mul] at hh
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hh.trans (add_le_add hb.1 hb.2)) (Nat.cast_nonneg l)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  field_simp
  linarith only [congrArg (fun v => v*K) (Real.sq_sqrt (Nat.cast_nonneg l))]

/-- Exact factorization into the product-sign count and the conditional
first-sign counts in its two groups. -/
theorem fair_factorization (hN : ∑ i, N i = l) :
    atom (biased 0) l N =
      fair (spinSize N true) (spinSize N false) *
      fair (N (true,true)) (N (false,false)) *
      fair (N (true,false)) (N (false,true)) := by
  have hp : ∏ i, biased 0 i ^ N i = (1/2:ℝ)^l * (1/2:ℝ)^l := by
    have he (i : Color) : biased 0 i = (1/2:ℝ)*(1/2:ℝ) := by norm_num [biased,factor]
    simp only [he,Finset.prod_pow_eq_pow_sum,hN]
    rw [mul_pow]
  rw [atom,hp,fair_formula,fair_formula,fair_formula,spinSize_total hN]
  have ht := spinSize_total hN
  rw [show (1/2:ℝ)^l * (1/2:ℝ)^l = (1/2:ℝ)^l * ((1/2:ℝ)^(spinSize N true) *
    (1/2:ℝ)^(spinSize N false)) by rw [← pow_add _ (spinSize N true),ht]]
  simp only [spinSize, Bool.not_true, Bool.not_false,ways,Color,Fintype.prod_prod_type,
    Fintype.prod_bool,Nat.cast_mul]
  field_simp

theorem spin_information (hl : 0 < l) (hN : ∑ i, N i = l) :
    binCost (spinSize N true) (spinSize N false) =
      l * information (avg (emp l N) spin) := by
  have hp := spinSize_exact hl hN true
  have hm := spinSize_exact hl hN false
  simp only [bit,ite_true,one_mul,Bool.false_eq_true,ite_false,neg_mul,
    ← sub_eq_add_neg] at hp hm
  rw [binCost,← Nat.cast_add,spinSize_total hN,hp,hm,information,← hp,← hm]
  field_simp

/-- Stirling's corrections for the two group sizes cancel between
the first and the last two binomial probabilities. -/
theorem binomial_mode (hl : 0 < l) (hN : ∑ i, N i = l) :
    atom (biased 0) l N * exp (l * information (avg (emp l N) spin) +
      (binCost (N (true,true)) (N (false,false)) +
       binCost (N (true,false)) (N (false,true)))) =
      atom (emp l N) l N := by
  rw [fair_factorization hN, ← spin_information hl hN, exp_add, exp_add,
    mode_eq hl hN, mul_assoc (fair _ _) (fair _ _) (fair _ _), mul_mul_mul_comm,
    fair_stirling, mul_mul_mul_comm (fair _ _), fair_stirling, fair_stirling, spinSize_total hN]
  have h₁ := correction_pos (N (true,true) + N (false,false))
  have h₂ := correction_pos (N (true,false) + N (false,true))
  have h₃ := correction_pos (N (true,true))
  have h₄ := correction_pos (N (false,false))
  have h₅ := correction_pos (N (true,false))
  have h₆ := correction_pos (N (false,true))
  simp only [spinSize,Bool.not_false,Bool.not_true,Color,Fintype.prod_prod_type,Fintype.prod_bool]
  field_simp

end GraphClustering.PairCount.Original
end
