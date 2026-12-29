module

public import BrownianPrefixes
public import CycleSearchTail
public import Mathlib.Analysis.PSeries

/-! Uniform increments of the Gaussian clock and summable weights of the lists. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortGaussian

open GaussianPath GraphClustering.Cycle

variable {m l j d : ℕ} {B : ℝ}

theorem time_step (m i : ℕ) :
    (m:ℝ)/4 ≤ (time m (i+1):ℝ) - time m i ∧
    (time m (i+1):ℝ) - time m i ≤ 2*(m:ℝ) := by
  change (m:ℝ)/4 ≤ cycleTime m (i+1) - cycleTime m i ∧
    cycleTime m (i+1) - cycleTime m i ≤ 2*(m:ℝ)
  constructor
  · let M : ℕ := 4^i
    have hM : 0 < M := by unfold M; positivity
    have hh : Icc 3 M ⊆ Icc 3 (M*4) := Icc_subset_Icc_right (by omega)
    have hs : Icc (2*M+1) (M*4) ⊆ Icc 3 (M*4) \ Icc 3 M := by
      intro k hk
      obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hk'⟩, fun hx => by
        have := (mem_Icc.mp hx).2
        omega⟩
    unfold cycleTime
    rw [pow_succ, ← mul_sub, ← sum_sdiff_eq_sub hh, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity)) (Nat.cast_nonneg _)
    refine le_trans ?_ (card_nsmul_le_sum _ _ (1/(2*((M*4:ℕ):ℝ))) fun k hk =>
      div_le_div_of_nonneg_left zero_le_one (by
        have hk' : 0 < k := by have := mem_Icc.mp hk; omega
        positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hk).2) (by norm_num)))
    rw [nsmul_eq_mul, Nat.card_Icc, show M*4+1-(2*M+1) = 2*M by omega]
    push_cast
    field_simp
    norm_num
  have h := (cycleTime_bounds m (i+1)).2
  rw [Nat.cast_succ] at h
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [h,(cycleTime_bounds m i).1,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]

theorem penalty_small (hj : 1 ≤ j) : searchPenalty j ≤ 100 * (j:ℝ)^(1/4:ℝ) := by
  have h : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : 1/2 ≤ log 2 := by
    have ht := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
    norm_num at ht
    linarith
  have hl : log (1 + (j:ℝ)) ≤ log 2 + log j := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have hq := log_le_rpow_div (Nat.cast_nonneg (α := ℝ) j) (by norm_num : (0:ℝ) < 1/4)
  have he : log (1 + (j:ℝ)) / log 2 ≤ 1 + 8*(j:ℝ)^(1/4:ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [hl,hq,mul_le_mul_of_nonneg_left h₂
      (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) (1/4:ℝ))]
  linarith only [searchPenalty_upper j,he,Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/4)]

def price (j : ℕ) := 1 / (1+(j:ℝ))^10

theorem price_sum : Summable price := by
  have hs := (Real.summable_one_div_nat_pow (p := 10)).mpr (by norm_num)
  refine ((summable_nat_add_iff 1).mpr hs).congr ?_
  intro k
  simp [price,add_comm]

theorem penalty_price (j : ℕ) : exp (-searchPenalty j) ≤ price j := by
  have he : exp (10 * log (1+(j:ℝ))) = (1+(j:ℝ))^10 := by
    rw [show (10:ℝ) = (↑(10:ℕ):ℝ) by norm_num, exp_natCast_mul, exp_log (by positivity)]
  refine (exp_le_exp.mpr (neg_le_neg (searchPenalty_lower j))).trans_eq ?_
  rw [exp_neg, he, price, one_div]

theorem card_price (hm : m = 2*d) (j : ℕ) :
    ((2:ℝ)^j)^d * exp (-cycleTime m j / 2) ≤ exp (m/2) := by
  have h : (m:ℝ) = 2*d := by exact_mod_cast hm
  have he : ((2:ℝ)^j)^d = exp (d * (j * log 2)) := by
    rw [exp_natCast_mul, exp_natCast_mul, exp_log (by norm_num)]
  rw [he, ← exp_add, exp_le_exp]
  linarith only [(cycleTime_bounds m j).1,
    congrArg (fun u : ℝ => u * (j * log 2)) h]

def budget (m : ℕ) (B : ℝ) := B * exp (m/2) * ∑' j, price j

theorem budget_nonneg (m : ℕ) (hB : 0 ≤ B) : 0 ≤ budget m B :=
  mul_nonneg (by positivity) (tsum_nonneg fun j => by unfold price; positivity)

theorem total_price {I : Type} [Fintype I] (hm : m = 2*d) (hB : 0 ≤ B)
    (v : I → ℕ) (hv : ∀ i, v i ∈ Icc 1 l)
    (hc : ∀ j ∈ Icc 1 l, ((univ.filter fun i => v i = j).card:ℝ) ≤ B*((2:ℝ)^j)^d) :
    (∑ i, exp (-cycleTime m (v i)/2 - searchPenalty (v i))) ≤ budget m B := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (fun i _ => hv i)]
  unfold budget
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (price_sum.sum_le_tsum (Icc 1 l) (fun _ _ => by unfold price; positivity)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have he : (∑ i ∈ univ.filter fun i => v i = j,
      exp (-cycleTime m (v i)/2 - searchPenalty (v i))) =
      ((univ.filter fun i => v i = j).card:ℝ) * exp (-cycleTime m j/2 - searchPenalty j) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [he, sub_eq_add_neg, exp_add, ← mul_assoc]
  refine mul_le_mul ?_ (penalty_price j) (exp_pos _).le (by positivity)
  exact (mul_le_mul_of_nonneg_right (hc j hj) (exp_pos _).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (card_price hm j) hB)

end GraphClustering.ShortGaussian
end
