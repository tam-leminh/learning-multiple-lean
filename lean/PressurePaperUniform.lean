module

public import PressureOriginalPairStirling

/-! A uniform upper bound on the largest four-colour multinomial atom. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace GraphClustering.PairCount.Paper
open Original

def uniformCost : ℝ := 16 * exp 5

theorem uniformCost_pos : 0 < uniformCost := by
  unfold uniformCost
  positivity

/-- Enlarge the total count to a multiple of four. Each of the four
factorial terms then has the same integer mode. -/
private theorem uniform_majorant (s k : ℕ) (N : State Color) (hs : ∑ i, N i = s)
    (hk : 0 < k) (hsk : s ≤ 4*k) :
    atom (biased 0) s N ≤ correction s * (exp k ^ 4 / exp s) / correction k ^ 4 := by
  have he : biased 0 = emp (4*k) (fun _ => k : State Color) := by
    funext i
    simp only [biased, factor, zero_mul, add_zero, emp, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hp : 0 < (s:ℝ)^s := by
    by_cases hz : s = 0
    · simp [hz]
    positivity
  have hfact : (s.factorial:ℝ) / ((↑(4*k):ℝ)^s) ≤ (s.factorial:ℝ) / ((s:ℝ)^s) := by
    exact div_le_div_of_nonneg_left (by positivity) hp
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsk) s)
  rw [he, emp_atom _ _ hs]
  have ht := prod_le_prod₀ (s := (univ : Finset Color))
    (fun i _ => term_nonneg k (N i)) (fun i _ => term_peak k (N i))
  rw [prod_const, card_univ, show Fintype.card Color = 4 by decide] at ht
  refine (mul_le_mul hfact ht (prod_nonneg fun i _ => term_nonneg _ _) (by positivity)).trans_eq ?_
  rw [correction_term, show correction s = (s.factorial:ℝ) / (s:ℝ)^s * exp s from rfl]
  field_simp

/-- The histogram estimate includes empty samples and all boundary cells. -/
theorem uniform_atom_le (s : ℕ) (N : State Color) (hs : ∑ i, N i = s) :
    atom (biased 0) s N ≤ uniformCost / (√(s+1:ℝ))^3 := by
  let k := s / 4 + 1
  have hk : 0 < k := by unfold k; omega
  have hl : s + 1 ≤ 4*k := by unfold k; omega
  have hu : 4*k ≤ s + 4 := by unfold k; omega
  have hcs : correction s ≤ exp 1 * √(s+1:ℝ) := by
    by_cases hz : s = 0
    · simp [hz, correction_zero]
    refine (correction_bounds s (Nat.pos_of_ne_zero hz)).2.trans ?_
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (exp_pos _).le
  have hck : √(s+1:ℝ) / 2 ≤ correction k := by
    refine le_trans ?_ (correction_bounds k hk).1
    rw [div_le_iff₀ (by norm_num)]
    have h := sqrt_le_sqrt (show (s:ℝ)+1 ≤ 4*k by exact_mod_cast hl)
    have h4 : √(4:ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [sqrt_mul (by norm_num), h4, mul_comm] at h
    exact h
  have he : exp k ^ 4 / exp s ≤ exp 4 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_sub, exp_le_exp]
    have : 4*(k:ℝ) ≤ s+4 := by exact_mod_cast hu
    norm_num
    linarith
  refine (uniform_majorant s k N hs hk (by omega)).trans ?_
  refine (div_le_div₀ (by have := correction_pos s; positivity)
    (mul_le_mul hcs he (by positivity) (by positivity))
    (by positivity) (pow_le_pow_left₀ (by positivity) hck 4)).trans_eq ?_
  rw [uniformCost, show (5:ℝ) = 1 + 4 by norm_num, Real.exp_add]
  field_simp
  ring

end GraphClustering.PairCount.Paper
end
