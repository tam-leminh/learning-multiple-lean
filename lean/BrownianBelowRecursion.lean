module

public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Scalar estimates for the discrete Brownian boundary. A fourth-root
buffer absorbs the overshoot using a sixth moment. The remaining
increments of the expected gap are summable after rescaling the
survival probability by the square root of the sample count. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.BrownianBelow

open Real

variable {A M ε : ℝ}

def root (i : ℕ) := (i:ℝ) ^ (1/4:ℝ)

def weight (i : ℕ) := 1 / root (i+1) ^ 5

def size (i : ℕ) := √((i:ℝ)+1)

theorem root_nonneg (i : ℕ) : 0 ≤ root i := by unfold root; positivity

theorem root_pos (i : ℕ) : 0 < root (i+1) := by unfold root; positivity

theorem root_mono : Monotone root := by
  intro i j hij
  exact rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hij) (by norm_num)

theorem root_power (i : ℕ) : root i ^ 4 = (i:ℝ) := by
  unfold root
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem root_size (i : ℕ) : root (i+1)^2 = size i := by
  unfold root size
  rw [← rpow_mul_natCast (Nat.cast_nonneg _), sqrt_eq_rpow]
  norm_num

theorem weight_nonneg (i : ℕ) : 0 ≤ weight i := by
  have := root_pos i
  unfold weight
  positivity

theorem weight_summable : Summable weight := by
  have hs := (summable_nat_add_iff 1).mpr
    (summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 5/4))
  refine hs.congr fun i => ?_
  unfold weight root
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem root_step (i : ℕ) : root (i+1) - root i ≤ weight i * size i := by
  have hi := root_nonneg i
  have hj := root_pos i
  have hs := root_mono (Nat.le_succ i)
  have hu : (root (i+1)-root i) * root (i+1)^3 ≤ 1 := by
    have hx := pow_le_pow_left₀ hi hs 3
    have hxy := mul_le_mul_of_nonneg_left hx hi
    have hy : root (i+1)^4 = (i:ℝ)+1 := by rw [root_power, Nat.cast_add,Nat.cast_one]
    linarith only [hxy, hy, root_power i]
  rw [weight, ← root_size,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hu (sq_nonneg (root (i+1))) using 1
  ring

theorem size_pos (i : ℕ) : 0 < size i := by unfold size; positivity

theorem size_half (n : ℕ) : size n ≤ 2 * size (n/2) := by
  unfold size
  rw [Real.sqrt_le_iff, mul_pow, sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_⟩
  have h : n ≤ 2*(n/2)+1 := by omega
  have hh : (n:ℝ) ≤ 2*↑(n/2:ℕ)+1 := by exact_mod_cast h
  linarith [Nat.cast_nonneg (α := ℝ) (n/2)]

/-- A contraction from the preceding half interval and a summable
increment estimate for D yield a uniform bound at the last index.
The hypotheses are needed only up to that index. -/
theorem recursion (hA : 0 ≤ A) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : ℝ) (l : ℕ) (Q D : ℕ → ℝ), 0 ≤ b →
      (∀ i, 0 ≤ Q i) → Q 0 ≤ 1 → D 0 ≤ b →
      (∀ i < l, D (i+1) ≤ D i + weight i * (A * Q i + M)) →
      (∀ n ≤ l, 0 < n → Q n ≤ Q (n/2)/2 + D n / ε) →
      Q l ≤ K * (1+b) := by
  let α := 1+2/ε
  let β := A*α+M
  have hα : 1 ≤ α := le_add_of_nonneg_right (by positivity)
  have hα' := zero_lt_one.trans_le hα
  have hβ : 0 ≤ β := by unfold β; positivity
  refine ⟨α * exp (β * ∑' i, weight i), by positivity, ?_⟩
  intro b l Q D hb hq hq₀ hd₀ hstep hhalf
  let w := fun i => weight i * (A * Q i + M)
  let B := fun n => 1+b + ∑ i ∈ range n, w i
  have hw (i) : 0 ≤ w i :=
    mul_nonneg (weight_nonneg _) (add_nonneg (mul_nonneg hA (hq _)) hM)
  have hB (n) : 1 ≤ B n := (le_add_of_nonneg_right hb).trans
    (le_add_of_nonneg_right (sum_nonneg fun i _ => hw i))
  have hB' : Monotone B := fun _ _ hij => add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun i _ _ => hw i))
  have hsucc (n) : B (n+1) = B n + w n := by simp only [B,sum_range_succ,add_assoc]
  have hd (n) (hn : n ≤ l) : D n ≤ B n := by
    induction n with
    | zero => simpa [B] using hd₀.trans (le_add_of_nonneg_left zero_le_one)
    | succ n ih =>
      rw [hsucc]
      exact (hstep n hn).trans (add_le_add (ih (by omega)) le_rfl)
  have hq' (n) (hn : n ≤ l) : Q n ≤ α * B n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hz : n = 0
      · subst n
        exact hq₀.trans (one_le_mul_of_one_le_of_one_le hα (hB _))
      have hi : n/2 < n := by omega
      have hj := (ih _ hi (hi.le.trans hn)).trans (mul_le_mul_of_nonneg_left (hB' hi.le) hα'.le)
      have hk := div_le_div_of_nonneg_right (hd _ hn) hε.le
      refine (hhalf n hn (by omega)).trans ?_
      have ht : α * B n = B n + 2 * (B n / ε) := by unfold α; ring
      linarith only [hj, hk, ht, hB n]
  have grow (n) (hn : n ≤ l) : B n ≤ (1+b) * exp (β * ∑ i ∈ range n, weight i) := by
    induction n with
    | zero => simp [B]
    | succ n ih =>
      rw [hsucc,sum_range_succ,mul_add,exp_add,← mul_assoc]
      have hinc : A * Q n + M ≤ β * B n := by
        rw [show β = A*α+M by rfl,add_mul,mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (hq' n (by omega)) hA)
          (le_mul_of_one_le_right hM (hB _))
      have hp := mul_le_mul_of_nonneg_left hinc (weight_nonneg n)
      have hx := mul_le_mul_of_nonneg_left (add_one_le_exp (β * weight n))
        (zero_le_one.trans (hB n))
      apply le_trans _ (mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le)
      unfold w
      linarith only [hp,hx]
  have hsum := weight_summable.sum_le_tsum (range l) (fun i _ => weight_nonneg i)
  refine (hq' l le_rfl).trans ?_
  rw [mul_right_comm α, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((grow l le_rfl).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hβ)) (by positivity))) hα'.le

end GraphClustering.BrownianBelow
end
