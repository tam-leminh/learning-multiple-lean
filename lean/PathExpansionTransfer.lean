module

public import PathExpansionOriginal

/-! Appendix N, Step 1. Change of the graph-generating propensities on
the event of square control, paying the three failure probabilities once. -/

@[expose] public section
noncomputable section
open Finset Real Filter
namespace GraphClustering.Path
open Degree

variable {ℓ n : ℕ} [NeZero ℓ] {η : Param ℓ} {δ R τ M B B' : ℝ}

omit [NeZero ℓ] in
private theorem square_mono (hn : 0 < n) {x : Fin n → Label ℓ}
    (hx : SquareControl η x B) (hB : B ≤ B') : SquareControl η x B' := by
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg n)) hl
  exact ⟨hx.1.trans h, hx.2.trans h⟩

private theorem transfer_fixed (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 ≤ n) (hc : 2*(2*R^2/δ) ≤ n) (F : JointTest ℓ n)
    (hF : ∀ x g h, F x g h ∈ Set.Icc (0:ℝ) 1)
    (h1 : Expect (jointMass (n:=n) η τ)
      (fun x _ _ => if SquareControl η x B then 0 else 1) ≤ 4 * (n:ℝ)^(-M))
    (h2 : Expect (jointMass (n:=n) η τ)
      (fun x _ h => if SquareControl η (swapLabels x h) B' then 0 else 1) ≤ 12 * (n:ℝ)^(-M))
    (h3 : exp (-(n:ℝ)) ≤ (n:ℝ)^(-M)) :
    Expect (jointMass η τ) F ≤ 17 * (n:ℝ)^(-M) +
      (n:ℝ)^swapExponent δ R (edgeThreshold δ R) (max B B') * Expect (swappedMass η τ) F := by
  let A : JointTest ℓ n := fun x _ _ => if SquareControl η x B then 0 else 1
  let H : JointTest ℓ n := fun x _ h => if SquareControl η (swapLabels x h) B' then 0 else 1
  let E : JointTest ℓ n := fun _ g _ => if edgeCount g ≤ edgeThreshold δ R * n then 0 else 1
  let d := (n:ℝ)^swapExponent δ R (edgeThreshold δ R) (max B B')
  have hn0 : 0 < n := by omega
  have hc' : 2*R^2/δ < n := by
    have h : 0 < (n:ℝ) := by exact_mod_cast hn0
    linarith
  have hE : Expect (jointMass η τ) E ≤ (n:ℝ)^(-M) :=
    (joint_edge_count_tail hδ hη ht hn0 hc'.le).trans h3


  calc
    _ ≤ Expect (jointMass η τ) (fun x g h => A x g h + H x g h + E x g h) +
        d * Expect (swappedMass η τ) F := by
      simp only [Expect, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro g _
      apply sum_le_sum
      intro h _
      have hp := jointMass_nonneg hδ hη ht hc'.le x g h
      have hq : 0 ≤ swappedMass η τ x g h :=
        jointMass_nonneg hδ hη ht hc'.le _ _ _
      have hF0 := (hF x g h).1
      have hF1 := (hF x g h).2
      by_cases hgood : SquareControl η x B ∧ SquareControl η (swapLabels x h) B' ∧
          edgeCount g ≤ edgeThreshold δ R * n
      · obtain ⟨hx, hy, hg⟩ := hgood
        have hr := swapFactor_ratio hδ hη ht hn hc x (swapLabels x h) g hg
          (square_mono hn0 hx (le_max_left _ _)) (square_mono hn0 hy (le_max_right _ _))
        simp only [A, H, E, ite_eq_left hx, ite_eq_left hy, ite_eq_left hg,
          add_zero, mul_zero, zero_add, jointMass_swap hδ hη ht hc']
        rw [mul_left_comm d, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hF0) hq
      · have hbad : 1 ≤ A x g h + H x g h + E x g h := by
          unfold A H E
          split_ifs <;> grind
        exact (mul_le_mul_of_nonneg_left (hF1.trans hbad) hp).trans
          (le_add_of_nonneg_right (mul_nonneg (by unfold d; positivity) (mul_nonneg hq hF0)))
    _ ≤ _ := by
      rw [Expect_add, Expect_add]
      apply add_le_add _ le_rfl
      exact (add_le_add (add_le_add h1 h2) hE).trans_eq (by ring)


/-- The uniform comparison follows from the tail bound on the auxiliary
sums. F can be any conditional event probability, so any extra variables
with the same conditional law in both experiments are allowed. -/
theorem swap_transfer_of_auxiliary (hδ : 0 < δ) (hR : δ ≤ R) (hM : 0 < M)
    (haux : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ),
      InBox δ R η → |τ| ≤ 1 → Expect (jointMass (n:=n) η τ)
        (fun x _ h => if SquareControl η (swapLabels x h) B then 0 else 1) ≤
          12 * (n:ℝ)^(-M)) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ),
      InBox δ R η → |τ| ≤ 1 → ∀ F : JointTest ℓ n,
      (∀ x g h, F x g h ∈ Set.Icc (0:ℝ) 1) →
        Expect (jointMass η τ) F ≤ 17 * (n:ℝ)^(-M) +
          (n:ℝ)^k * Expect (swappedMass η τ) F := by
  obtain ⟨B, hb, h1⟩ := original_control (ℓ := ℓ) hδ hR M hM
  obtain ⟨B', _, h2⟩ := haux
  refine ⟨swapExponent δ R (edgeThreshold δ R) (max B B'), ?_, ?_⟩
  · have hl := log_pos (by norm_num : (1:ℝ) < 2)
    have hm := hb.trans_le (le_max_left B B')
    have hR0 := hδ.trans_le hR
    unfold swapExponent swapError edgeThreshold
    dsimp only
    positivity
  · have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually (eventually_ge_atTop (2*(2*R^2/δ))),
      h1, h2, exp_neg_le_pow M] with n hn hc ho ha he
    intro η τ hη ht F hF
    exact transfer_fixed hδ hη ht hn hc F hF (ho η τ hη ht) (ha η τ hη ht) he

end GraphClustering.Path
end
