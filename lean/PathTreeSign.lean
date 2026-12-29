module

public import PathTreeSignMask
public import PathTreeSignExact

/-! One-edge costs after conditioning on marked flags. Interior edges
of an open path retain the factor of the interaction magnitude. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree

variable {j : ℕ} {p τ : ℝ}

private theorem cost_nn {I : Type} [DecidableEq I] (M : Finset I)
    (w : I → Bool → ℝ) (i : I) : 0 ≤ cost M w i := by
  unfold cost
  split
  · exact sum_nonneg fun _ _ => abs_nonneg _
  · exact abs_nonneg _

private theorem coin_nn (hp : 0 ≤ p ∧ p ≤ 1/2) (ht : |τ| ≤ 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (a : Bool) : 0 ≤ coin (p*(1+τ*s)) a := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have h : 0 ≤ 1+τ*s ∧ 1+τ*s ≤ 2 := by
    rcases hs with rfl | rfl <;> constructor <;> linarith
  unfold coin
  split
  · exact mul_nonneg hp.1 h.1
  · exact sub_nonneg.mpr ((mul_le_mul hp.2 h.2 h.1 (by norm_num)).trans_eq (by norm_num))

def expense (M : Finset (EdgeAt j)) (trace : Bool) (p : EdgeAt j → ℝ)
    (τ : ℝ) (e : EdgeAt j) (s : ℝ) :=
  cost M (fun d => factor trace (p d) τ s) e

theorem expense_bound (M : Finset (EdgeAt j)) (trace : Bool) (p : EdgeAt j → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2) (ht : |τ| ≤ 1) (e : EdgeAt j) :
    (expense M trace p τ e 1 + expense M trace p τ e (-1))/2 ≤
      (if e ∈ M then 2 else if trace then 1 else |τ|) * p e := by
  have hp₀ := (hp e).1
  have hu : 0 ≤ 1 - p e := by linarith [(hp e).2]
  have hv : p e * (1 - p e) ≤ p e := mul_le_of_le_one_right hp₀ (by linarith)
  cases trace
  · by_cases hm : e ∈ M
    · have hh (s : ℝ) (hs : s = 1 ∨ s = -1) :
          expense M false p τ e s =
            p e*(1+τ*s)*(1-p e) + (1-p e*(1+τ*s))*p e := by
        have h : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        simp only [expense, cost, hm, ite_true, Fintype.sum_bool, factor,
          Bool.false_eq_true, ite_false, abs_mul, abs_of_nonneg (coin_nn (hp e) ht hs _), h,
          one_mul, bit, zero_sub, abs_neg, abs_of_nonneg hu, abs_of_nonneg hp₀]
        rfl
      rw [hh 1 (Or.inl rfl),hh (-1) (Or.inr rfl),ite_eq_left hm]
      linarith only [hv]
    · have hh (s : ℝ) (hs : s = 1 ∨ s = -1) :
          expense M false p τ e s = |τ| * p e := by
        simp only [expense, cost, hm, ite_false, Fintype.sum_bool, factor,
          Bool.false_eq_true, coin, ite_true, bit]
        conv_rhs => rw [← abs_of_nonneg hp₀, ← abs_mul]
        congr 1
        rcases hs with rfl | rfl <;> ring
      rw [hh 1 (Or.inl rfl),hh (-1) (Or.inr rfl),ite_eq_right hm]
      simp
  · have hh (s : ℝ) (hs : s = 1 ∨ s = -1) :
        expense M true p τ e s = ∑ a, factor true (p e) τ s a := by
      have hnn (a : Bool) : 0 ≤ factor true (p e) τ s a :=
        mul_nonneg (coin_nn (hp e) ht hs a) (sq_nonneg _)
      unfold expense cost
      split
      · simp only [abs_of_nonneg (hnn _)]
      · exact abs_of_nonneg (sum_nonneg fun a _ => hnn a)
    rw [hh 1 (Or.inl rfl), hh (-1) (Or.inr rfl), ← sum_add_distrib, sum_div]
    simp only [factor_mean,ite_true, ← mul_sum,coin_total, mul_one]
    split <;> linarith

private theorem prod_cost (M : Finset (EdgeAt j)) (hM : M.card ≤ 2)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (∏ e : EdgeAt j, if e ∈ M then (2:ℝ) else r) ≤ 4 * r^(j-2) := by
  have hc : Fintype.card (EdgeAt j) = j := by
    change Fintype.card ↥(line j) = j
    rw [Fintype.card_coe,line_card]
  rw [← prod_sdiff (subset_univ M)]
  have hi : (∏ e ∈ M, if e ∈ M then (2:ℝ) else r) = 2^M.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => ite_eq_left hi
  have ho : (∏ e ∈ univ \ M, if e ∈ M then (2:ℝ) else r) = r^(j-M.card) := by
    rw [show j-M.card = (univ \ M).card by rw [card_sdiff_of_subset (subset_univ _),card_univ,hc],
      ← prod_const]
    exact prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  rw [hi,ho,mul_comm]
  exact mul_le_mul ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hM).trans_eq (by norm_num))
    (pow_le_pow_of_le_one hr hr₁ (by omega)) (by positivity) (by norm_num)

theorem avg_bound (trace : Bool) {p : EdgeAt j → ℝ} {τ B : ℝ} (hj : 0 < j)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2) (ht : |τ| ≤ 1) (T : Signs j → Flags j → ℝ)
    (hT : ∀ z b, |T z b| ≤ B)
    (hdep : ∀ z b b', Endpoint.leftCount hj b = Endpoint.leftCount hj b' →
      Endpoint.rightCount hj b = Endpoint.rightCount hj b' → T z b = T z b') :
    |avg trace p τ T| ≤ 4 * B * (∏ e, p e) * (if trace then 1 else |τ|^(j-2)) := by
  let M : Finset (EdgeAt j) :=
    {Endpoint.pathSlot ⟨0,hj⟩,Endpoint.pathSlot ⟨j-1,by omega⟩}
  have hM : M.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hB := (abs_nonneg _).trans (hT (fun _ => true) (fun _ => true))
  let f := expense M trace p τ
  have hm (z : Signs j) :
      |∑ b, weight trace p τ z b * T z b| ≤ B * ∏ e, f e (sign z e) := by
    have hmask (a : Flags j) : T z (mask M a) = T z a := by
      apply hdep
      · simp [Endpoint.leftCount, mask, M]
      · simp [Endpoint.rightCount, mask, M]
    refine (mask_bound M (fun e => factor trace (p e) τ (sign z e)) (T z) (hT z) hmask).trans_eq ?_
    congr 1
  rw [avg, abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(j+1))]
  apply (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun z _ => hm z)) (by positivity)).trans
  rw [← mul_sum, mul_div_assoc, line_product]
  let r := if trace then (1:ℝ) else |τ|
  have hr : 0 ≤ r := by unfold r; split <;> positivity
  have hr₁ : r ≤ 1 := by unfold r; split <;> simp [ht]
  have hprod : (∏ e, (f e 1 + f e (-1))/2) ≤
      (∏ e, if e ∈ M then (2:ℝ) else r) * ∏ e, p e := by
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ ?_ (fun e _ => expense_bound M trace p hp ht e)
    intro e _
    exact div_nonneg (add_nonneg (cost_nn _ _ _) (cost_nn _ _ _)) (by norm_num)
  have hmul := hprod.trans (mul_le_mul_of_nonneg_right (prod_cost M hM hr hr₁)
    (prod_nonneg fun e _ => (hp e).1))
  apply (mul_le_mul_of_nonneg_left hmul hB).trans_eq
  rw [show r^(j-2) = (if trace then 1 else |τ|^(j-2)) by unfold r; cases trace <;> simp]
  ring

end GraphClustering.Path.Tree
end

