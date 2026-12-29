module

public import PressureOriginalPair
public import ReferenceFactorial

/-! Elementary two-sided Stirling bounds for histogram probabilities.
The squared correction telescopes with a rational error. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

private theorem log_upper (x : ℝ) (hx : 0 ≤ x) :
    2*x ≤ exp x - exp (-x) := by
  let f (u : ℝ) := exp u - exp (-u) - 2*u
  have h : Monotone f := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun u => exp u - exp (-u) * (-1) - 2*1)
      (fun u => ?_) (fun u => ?_)
    · exact ((hasDerivAt_exp u).sub ((hasDerivAt_id' u).neg.exp)).sub
        ((hasDerivAt_id' u).const_mul 2)
    · change 0 ≤ exp u - exp (-u) * (-1) - 2*1
      linarith [add_one_le_exp u,add_one_le_exp (-u)]
  have hh := h hx
  simp [f] at hh
  linarith

private theorem log_step {x : ℝ} (hx : 0 < x) :
    2 ≤ (2*x+1)*log ((x+1)/x) ∧
    (2*x+1)*log ((x+1)/x) ≤ 2+1/x-1/(x+1) := by
  have hu : 0 ≤ log ((x+1)/x) := log_nonneg ((one_le_div hx).mpr (by linarith))
  have he := Reference.exp_fraction hu
  have hh := log_upper _ hu
  rw [exp_log (by positivity)] at he
  rw [exp_neg,exp_log (by positivity),inv_div] at hh
  field_simp at he
  constructor
  · linarith
  · have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*x+1 by positivity)
    field_simp at h ⊢
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*x+1 by positivity)]

def correction (k : ℕ) := k.factorial / (k:ℝ)^k * exp k

theorem correction_zero : correction 0 = 1 := by simp [correction]

theorem correction_pos (k : ℕ) : 0 < correction k := by
  by_cases h : k = 0
  · rw [h,correction_zero]; norm_num
  unfold correction
  positivity

private def residual (k : ℕ) := 2*log (correction k) - log k

private theorem residual_step (k : ℕ) (hk : 0 < k) :
    residual (k+1) - residual k =
      2 - (2*(k:ℝ)+1)*log (((k:ℝ)+1)/k) := by
  have hk' : 0 < (k:ℝ) := by positivity
  unfold residual correction
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    Real.log_mul (by positivity) (exp_pos _).ne',Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),log_pow,log_exp,
    Real.log_mul (by positivity) (exp_pos _).ne',Real.log_div (by positivity) (by positivity),
    log_pow,log_exp,Real.log_div (by positivity) hk'.ne',Nat.cast_succ]
  ring

private theorem residual_bound (k : ℕ) (hk : 0 < k) :
    1/(k:ℝ) ≤ residual k ∧ residual k ≤ 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [residual,correction]
  | succ k hk ih =>
    have h := log_step (by positivity : 0 < (k:ℝ))
    have hh := residual_step k hk
    rw [Nat.cast_succ]
    constructor <;> linarith [h.1,h.2,ih.1,ih.2]

theorem correction_bounds (k : ℕ) (hk : 0 < k) :
    √k ≤ correction k ∧ correction k ≤ exp 1 * √k := by
  have h := residual_bound k hk
  unfold residual at h
  have h₁ := correction_pos k
  have h₂ : 0 < √k := by positivity
  rw [← log_le_log_iff h₂ h₁,← log_le_log_iff h₁ (mul_pos (exp_pos _) h₂),
    log_mul (exp_pos _).ne' h₂.ne',log_exp,log_sqrt (by positivity)]
  constructor <;> linarith [h.1,h.2,show 0 ≤ 1/(k:ℝ) by positivity]

theorem correction_term (k : ℕ) :
    term k k = exp k / correction k := by
  by_cases h : k = 0
  · simp [h,term,correction_zero]
  rw [term,correction]
  field_simp

theorem mode_eq {N : State Color} (_hl : 0 < l) (hN : ∑ i, N i = l) :
    atom (emp l N) l N = correction l / ∏ i, correction (N i) := by
  rw [emp_atom l N hN]
  simp only [correction_term,prod_div_distrib,← Real.exp_sum,← Nat.cast_sum,hN]
  rw [correction]
  ring

theorem mode_lower {N : State Color} (hl : 0 < l) (hN : ∑ i, N i = l) :
    1/(exp 1 ^ 4 * √l ^ 3) ≤ atom (emp l N) l N := by
  have hv (i : Color) : correction (N i) ≤ exp 1 * √l := by
    by_cases h : N i = 0
    · rw [h,correction_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr zero_le_one)
        (Real.one_le_sqrt.mpr (by exact_mod_cast hl))
    have hu : N i ≤ l := (single_le_sum (fun j _ => Nat.zero_le (N j))
      (mem_univ i)).trans_eq hN
    refine (correction_bounds _ (Nat.pos_of_ne_zero h)).2.trans ?_
    gcongr
  have hd := prod_le_prod₀ (s := univ) (fun i _ => (correction_pos _).le) (fun i _ => hv i)
  rw [prod_const,card_univ,show Fintype.card Color = 4 by decide] at hd
  have he : 0 < ∏ i, correction (N i) := prod_pos fun _ _ => correction_pos _
  rw [mode_eq hl hN]
  refine le_trans (b := √l / (exp 1 * √l)^4) (le_of_eq ?_)
    (div_le_div₀ (correction_pos _).le (correction_bounds _ hl).1 he hd)
  field_simp

theorem mode_upper {N : State Color} (hl : 0 < l) (hN : ∑ i, N i = l)
    {c : ℝ} (hc : 0 < c) (h : ∀ i, c ≤ emp l N i) :
    atom (emp l N) l N ≤ exp 1 / (√c ^ 4 * √l ^ 3) := by
  have hv (i : Color) : √c * √l ≤ correction (N i) := by
    have hp := h i
    rw [emp,le_div_iff₀ (by positivity)] at hp
    have hq : 0 < (N i:ℝ) := lt_of_lt_of_le (by positivity) hp
    rw [← sqrt_mul hc.le]
    exact (sqrt_le_sqrt hp).trans (correction_bounds _ (by exact_mod_cast hq)).1
  have hd := prod_le_prod₀ (s := univ) (fun i _ => by positivity) (fun i _ => hv i)
  rw [prod_const,card_univ,show Fintype.card Color = 4 by decide] at hd
  rw [mode_eq hl hN]
  refine (div_le_div₀ (by positivity) (correction_bounds _ hl).2 (by positivity) hd).trans_eq ?_
  field_simp

end GraphClustering.PairCount.Original
end
