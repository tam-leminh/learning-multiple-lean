module

public import PathColorGraph

/-! Step 7. An exceptional graph event controls all lengths, fitted degree
parameters and auxiliary draws before any colors are sampled. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Color

open Finset Degree

variable {n L ℓ : ℕ} {δ R τ A D : ℝ} {η : Param ℓ}

def base (δ R A : ℝ) : ℝ := 1 + 2*R^2/δ + A

def bad (L : ℕ) (A D : ℝ) (g : Graph n) : Prop :=
  ∃ k : Fin L, D < total (envelope A g) (k.val+1)

theorem total_nonneg (hA : 0 ≤ A) (g : Graph n) (j : ℕ) :
    0 ≤ total (envelope A g) j := by
  apply sum_nonneg
  intro p _
  split
  · apply prod_nonneg
    intro i _
    simp only [envelope, Matrix.of_apply]
    unfold bit
    split <;> positivity
  · exact le_rfl

open scoped Classical in
/-- Markov's inequality simultaneously over lengths 1 through L. -/
theorem graph_tail (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hc : 2*R^2/δ ≤ n) (hA : 0 ≤ A) (hD : 0 < D) (L : ℕ) :
    graphAvg (n := n) η τ (fun g => if bad L A D g then 1 else 0) ≤
      (L:ℝ) * (n * (base δ R A)^L) / D := by
  let F := fun (k : Fin L) (g : Graph n) => total (envelope A g) (k.val+1)
  have hb : ∀ k, graphAvg η τ (F k) ≤ (n:ℝ) * (base δ R A)^L := by
    intro k
    refine (total_mean hδ hη ht hn hA (k.val+1)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hr : (0:ℝ) ≤ 2*R^2/δ := by positivity
    unfold base
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 2*R^2/δ+A ≤ 1+2*R^2/δ+A) _).trans
      (pow_le_pow_right₀ (by linarith) k.isLt)
  calc
    _ ≤ graphAvg η τ (fun g => ∑ k, F k g / D) := by
      apply graph_mono hδ hη ht hc
      intro g
      have hp (k : Fin L) : 0 ≤ F k g / D := div_nonneg (total_nonneg hA g _) hD.le
      split
      next he =>
        obtain ⟨k,hk⟩ := he
        exact ((one_le_div hD).mpr hk.le).trans (single_le_sum (f := fun k => F k g / D)
          (fun k _ => hp k) (mem_univ k))
      next => exact sum_nonneg fun k _ => hp k
    _ = ∑ k, graphAvg η τ (F k) / D := by
      rw [graph_sum η τ (fun k g => F k g / D)]
      apply sum_congr rfl
      intro k _
      simp only [graphAvg, edgeAvg, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    _ ≤ ∑ _ : Fin L, (n:ℝ) * (base δ R A)^L / D := sum_le_sum fun k _ =>
      div_le_div_of_nonneg_right (hb k) hD.le
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

open scoped Classical in
theorem fitted_tail {Q : ℕ} {ε : ℝ} {g : Graph n} (hg : Upper g)
    (hδ : 0 < δ) (hfit : InBox δ R η) (J : Fin n → Fin ℓ)
    (hgood : ¬ bad L (R^2/δ) D g) (hQ : 0 < Q) (hε : 0 < ε) :
    avg (fun C : Draws n L Q =>
      if ∃ t, |t| ≤ 1 ∧ ε < pathError (fromGraph η g J) C t then 1 else 0) ≤
      (L:ℝ)^2 * (D^2 * Real.exp (2*L+2) / Q) / ε^2 := by
  refine uniform_path_tail (centered_envelope hδ hfit hg J) hQ ?_ hε
  intro j hj hj'
  cases j with
  | zero => omega
  | succ j => exact le_of_not_gt fun h => hgood ⟨⟨j,hj'⟩,h⟩

end GraphClustering.Path.Color
end
