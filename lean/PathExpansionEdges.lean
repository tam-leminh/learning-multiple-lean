module

public import PathSwapAverage
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Appendix N, Step 1. Bounding the number of observed edges. -/

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Topology
namespace GraphClustering.Path
open Degree

variable {ℓ n : ℕ} {η : Param ℓ} {δ R τ M C : ℝ}

def edgeCount (g : Graph n) : ℝ := ∑ e, if g e then (1:ℝ) else 0

def edgeThreshold (δ R : ℝ) : ℝ := 2*R^2/δ * exp 1 + 1

private theorem weighted_edges (p : Edge n → ℝ) :
    edgeAvg p (fun g => exp (edgeCount g)) =
      ∏ i, (1 + p i * (exp 1 - 1)) := by
  let f (i : Edge n) (b : Bool) := coin (p i) b * exp (if b then (1:ℝ) else 0)
  calc
    _ = ∑ g : Graph n, ∏ e, f e (g e) := by
      simp only [f, edgeAvg, edgeCount, prod_mul_distrib, Real.exp_sum]
    _ = ∏ e, ∑ b, f e b := (Fintype.prod_sum (κ := fun _ => Bool) f).symm
    _ = _ := by
      apply prod_congr rfl
      intro e _
      simp [f, coin]
      ring

private theorem weighted_edges_bound (hn : 0 < (n:ℝ))
    (p : Edge n → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) (C/n)) :
    edgeAvg p (fun g => exp (edgeCount g)) ≤ exp (n * C * exp 1) := by
  rw [weighted_edges]
  calc
    _ ≤ ∏ _ : Edge n, exp (C/n * exp 1) := by
      apply prod_le_prod₀
      · intro e _
        exact add_nonneg zero_le_one
          (mul_nonneg (hp e).1 (sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one)))
      intro e _
      have h := (mul_le_mul_of_nonneg_left (sub_le_self (exp 1) zero_le_one) (hp e).1).trans
        (mul_le_mul_of_nonneg_right (hp e).2 (exp_pos 1).le)
      exact (add_le_add_right h 1).trans (by rw [add_comm]; exact add_one_le_exp _)
    _ = _ := by
      rw [prod_const, card_univ, ← exp_natCast_mul]
      simp only [Edge, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      congr 1
      field_simp


/-- The edge count has an exponentially decreasing upper tail conditional
on all vertex labels. -/
theorem edge_count_tail (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hc : 2*R^2/δ ≤ n) (x : Fin n → Label ℓ) :
    edgeAvg (edgeRate η τ x)
      (fun g => if edgeCount g ≤ edgeThreshold δ R * n then 0 else 1) ≤ exp (-(n:ℝ)) := by
  let C := 2*R^2/δ
  let p := edgeRate η τ x
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp (e : Edge n) : p e ∈ Set.Icc (0:ℝ) (C/n) := rate_bounds hδ hη ht x e
  have hw (e : Edge n) (b : Bool) : 0 ≤ coin (p e) b := by
    unfold coin
    split
    · exact (hp e).1
    · exact sub_nonneg.mpr ((hp e).2.trans ((div_le_one hn').mpr hc))
  apply le_of_mul_le_mul_right _ (exp_pos (edgeThreshold δ R * n))
  rw [← exp_add, show -(n:ℝ) + edgeThreshold δ R * n = n * C * exp 1 by
    unfold edgeThreshold C; ring]
  apply le_trans _ (weighted_edges_bound hn' p hp)
  rw [edgeAvg, sum_mul, edgeAvg]
  apply sum_le_sum
  intro g _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun e _ => hw e (g e))
  split
  · rw [zero_mul]; exact (exp_pos _).le
  next h =>
    rw [one_mul]
    exact exp_le_exp.mpr (lt_of_not_ge h).le


/-- Exponential edge-count errors can be absorbed at any prescribed
polynomial failure exponent. -/
theorem exp_neg_le_pow (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, exp (-(n:ℝ)) ≤ (n:ℝ)^(-M) := by
  have ht : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h0 := ht.const_mul M
  rw [mul_zero] at h0
  filter_upwards [eventually_gt_atTop 0,
    h0.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change M * (log n / n) < 1 at h
  rw [← mul_div_assoc, div_lt_one hn'] at h
  rw [Real.rpow_def_of_pos hn', exp_le_exp]
  linarith


/-- Average the conditional bound over the original labels and the posterior draws. -/
theorem joint_edge_count_tail [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hc : 2*R^2/δ ≤ n) :
    Expect (jointMass (n:=n) η τ)
      (fun _ g _ => if edgeCount g ≤ edgeThreshold δ R * n then 0 else 1) ≤ exp (-(n:ℝ)) := by
  rw [Expect_joint hδ hη τ, jointAvg]
  calc
    _ ≤ ∑ x : Fin n → Label ℓ, (∏ i, labelWeight η (x i)) * exp (-(n:ℝ)) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (edge_count_tail hδ hη ht hn hc x) ?_
      exact prod_nonneg fun i _ => half_pos (hδ.trans_le (hη.weight (x i).1)) |>.le
    _ = _ := by
      rw [← sum_mul, product_total (w := fun _ : Fin n => labelWeight η)
        (fun _ => label_total hη), one_mul]

end GraphClustering.Path
end
