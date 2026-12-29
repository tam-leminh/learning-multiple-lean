module

public import LoadInflatedBase

/-! Exact low-order moments of the product of two inflated loadings and a recursion for the remaining moments. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.LoadingPath

open PairCount

variable {n p : ℕ} {u r A ν β x y : ℝ}

def W (j k : Fin 3) : ℝ := √(j.val:ℝ) * √(k.val:ℝ)

def avg (u : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j, ∑ k, inflated u j * inflated u k * f (W j k)

def moment (u : ℝ) (l : ℕ) := avg u (fun w => w^l)

def first (u : ℝ) := (u * (1 + √2))^2

def second (u : ℝ) := (3*u)^2

theorem second_ge (hu : 1/3 ≤ u) : 1 ≤ second u := by
  unfold second
  nlinarith

theorem moment_zero (u : ℝ) : moment u 0 = 1 := by
  simp only [moment,avg,pow_zero,mul_one,← mul_sum,inflated_sum]

theorem moment_pos_order (u : ℝ) {l : ℕ} (hl : 0 < l) :
    moment u l = (u * (1 + (√2)^l))^2 := by
  have hsum : moment u l = (∑ j, inflated u j * (√(j.val:ℝ))^l)^2 := by
    rw [moment,avg,sq,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [W,mul_pow]
    ring
  rw [hsum]
  simp [Fin.sum_univ_three,inflated,zero_pow hl.ne',mul_add]

theorem moment_one (u : ℝ) : moment u 1 = first u := by
  rw [moment_pos_order u one_pos,pow_one,first]

theorem moment_two (u : ℝ) : moment u 2 = second u := by
  rw [moment_pos_order u (by norm_num : 0 < 2),Real.sq_sqrt (by norm_num),second]
  ring

theorem moment_nonneg (u : ℝ) (l : ℕ) : 0 ≤ moment u l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [moment_zero]; exact zero_le_one
  rw [moment_pos_order u hl]
  exact sq_nonneg _

theorem moment_three (u : ℝ) : moment u 3 ≤ 3 * moment u 1 := by
  rw [moment_one,first,moment_pos_order u (by norm_num : 0 < 3),pow_succ (√2) 2,
    Real.sq_sqrt (by norm_num),mul_pow u,mul_pow u,← mul_assoc, mul_comm 3, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]) (sq_nonneg u)

theorem moment_four (u : ℝ) : moment u 4 ≤ 3 * moment u 2 := by
  rw [moment_two,second,moment_pos_order u (by norm_num : 0 < 4),
    show (√2)^4 = 4 by rw [show 4 = (2:ℕ)*2 by norm_num,pow_mul,
      Real.sq_sqrt (by norm_num)]; norm_num]
  nlinarith [sq_nonneg u]

theorem moment_bound (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (l : ℕ) :
    moment u (l+2) ≤ 4 * moment u l := by
  unfold moment avg
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hW : W j k ^ 2 ≤ 4 := by
    rw [W,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have hj : (j.val:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
    have hk : (k.val:ℝ) ≤ 2 := by exact_mod_cast (show k.val ≤ 2 by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
  have hw : 0 ≤ W j k := by unfold W; positivity
  dsimp only
  rw [pow_add,← mul_assoc,mul_comm 4]
  exact mul_le_mul_of_nonneg_left hW (mul_nonneg
    (mul_nonneg (inflated_nonneg hu hu' _) (inflated_nonneg hu hu' _)) (pow_nonneg hw _))

theorem moment_next (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (l : ℕ) (hl : l ≠ 1) :
    moment u (l+2) ≤ ((l:ℝ)+1) * second u * moment u l := by
  have hh := second_ge hu
  match l with
  | 0 => norm_num [moment_two,moment_zero]
  | 1 => exact (hl rfl).elim
  | 2 =>
    refine (moment_four u).trans (mul_le_mul_of_nonneg_right ?_ (moment_nonneg _ _))
    norm_num
    linarith
  | k+3 =>
    refine (moment_bound hu hu' _).trans (mul_le_mul_of_nonneg_right ?_ (moment_nonneg _ _))
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

end GraphClustering.LoadingPath
end
