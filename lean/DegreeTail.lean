module

public import DegreeLaw
public import DegreeSensitivity

/-!
Appendix N, equation (34) for each empirical degree frequency.
First condition on the vertex labels, including their signs. The per-edge
activity is at most C/n. For the conditional mean the n labels each have
activity at most one. The same variance bound works for both stages.
-/

@[expose] public section
open Finset Real
namespace GraphClustering.Degree

private theorem total_tail {L X : Type*} [Fintype L] [Fintype X]
    (P : L → ℝ) (Q : L → X → ℝ) (f : X → ℝ) (m : L → ℝ) (M t B : ℝ)
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x g, 0 ≤ Q x g)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∀ x, ∑ g, Q x g = 1)
    (hp : ∑ x, P x * (if t < |m x - M| then 1 else 0) ≤ 2 * B)
    (hq : ∀ x, ∑ g, Q x g * (if t < |f g - m x| then 1 else 0) ≤ 2 * B) :
    ∑ x, P x * (∑ g, Q x g * (if 2 * t < |f g - M| then 1 else 0)) ≤ 4 * B := by
  have hpt (x : L) (g : X) :
      (if 2 * t < |f g - M| then (1 : ℝ) else 0) ≤
      (if t < |f g - m x| then 1 else 0) + (if t < |m x - M| then 1 else 0) := by
    have htri := abs_sub_le (f g) (m x) M
    split_ifs <;> linarith
  have hx (x : L) :
      (∑ g, Q x g * (if 2 * t < |f g - M| then 1 else 0)) ≤
      2 * B + (if t < |m x - M| then 1 else 0) := by
    apply le_trans (sum_le_sum (s := univ) fun g _ =>
      mul_le_mul_of_nonneg_left (hpt x g) (hQ x g))
    simp only [mul_add, sum_add_distrib, ← sum_mul, hQ1, one_mul]
    exact add_le_add (hq x) le_rfl
  apply le_trans (sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (hx x) (hP x))
  simp only [mul_add, sum_add_distrib, ← sum_mul, hP1, one_mul]
  linarith only [hp]

variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {τ t : ℝ}

private theorem edge_variance {C : ℝ} (hC : 0 ≤ C) (hn : 0 < n) :
    (2 / (n : ℝ)) ^ 2 * (∑ _ : Edge n, C / n) ≤ 16 * (1 + C) ^ 2 / n := by
  calc
    _ = (4 * C) / n := by
      simp only [sum_const, card_univ, Edge, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C]) (by positivity)

private theorem vertex_variance {C : ℝ} (hC : 0 ≤ C) (hn : 0 < n) :
    (4 * C / n) ^ 2 * (∑ _ : Fin n, (1 : ℝ)) ≤ 16 * (1 + C) ^ 2 / n := by
  calc
    _ = (16 * C ^ 2) / n := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- Two-sided concentration of the frequency of vertices of degree k. -/
theorem freq_tail [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 1 + 2 * R ^ 2 / δ ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    graphAvg (n := n) η τ (fun g =>
      if 2 * t < |freq k g - graphAvg (n := n) η τ (freq k)| then 1 else 0) ≤
    4 * exp (-(n * t ^ 2) / (64 * (1 + 2 * R ^ 2 / δ) ^ 2)) := by
  let C := 2 * R ^ 2 / δ
  have hC : 0 ≤ C := by unfold C; positivity
  change 1 + C ≤ (n : ℝ) at hn
  have hcn : C ≤ (n : ℝ) := by linarith
  have hn' : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  have hl (u : Label ℓ) : 0 ≤ labelWeight η u :=
    div_nonneg (hδ.le.trans (hη.weight u.1)) (by norm_num)
  have hp (x : Fin n → Label ℓ) (e : Edge n) :
      edgeRate η τ x e ∈ Set.Icc (0 : ℝ) (C / n) := rate_bounds hδ hη ht x e
  have he (x : Fin n → Label ℓ) (e : Edge n) (b : Bool) :
      0 ≤ coin (edgeRate η τ x e) b := by
    unfold coin
    split
    · exact (hp x e).1
    exact sub_nonneg.mpr ((hp x e).2.trans (div_le_one_of_le₀ hcn (by positivity)))
  rw [show 64 * (1 + 2 * R ^ 2 / δ) ^ 2 = 4 * (16 * (1 + C) ^ 2) by unfold C; ring]
  refine total_tail (fun x : Fin n → Label ℓ => ∏ i, labelWeight η (x i))
    (fun x (g : Graph n) => ∏ e, coin (edgeRate η τ x e) (g e))
    (freq k) (fun x => edgeAvg (edgeRate η τ x) (freq k)) (graphAvg (n := n) η τ (freq k))
    t _ (fun _ => prod_nonneg fun _ _ => hl _) (fun _ _ => prod_nonneg fun _ _ => he _ _ _)
    (product_total (w := fun _ : Fin n => labelWeight η) (fun _ => label_total hη))
    (fun x => product_total (w := fun e => coin (edgeRate η τ x e)) (fun _ => coin_total _)) ?_ ?_
  · have hd : 4 * C / n ≤ 2 * (16 * (1 + C) ^ 2) / n :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C]) (by positivity)
    exact finite_tail_opt (w := fun _ : Fin n => labelWeight η) (p := fun _ => 1)
      (H := fun x => edgeAvg (edgeRate η τ x) (freq k))
      (fun _ => hl) (fun _ => label_total hη) (fun _ => (0, false))
      (fun _ => sub_le_self _ (hl _)) (by positivity)
      (edgeAvg_lip hn' hC hp hcn k) hn' (by positivity) (vertex_variance hC hn') hd ht0 ht1
  · intro x
    have hd : 2 / (n : ℝ) ≤ 2 * (16 * (1 + C) ^ 2) / n :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C]) (by positivity)
    have ha (i : Edge n) : 1 - coin (edgeRate η τ x i) false ≤ C / n := by
      simpa [coin] using (hp x i).2
    exact finite_tail_opt (w := fun e => coin (edgeRate η τ x e)) (p := fun _ => C / n)
      (H := freq k) (he x) (fun _ => coin_total _) (fun _ => false) ha (by positivity)
      (freq_edge_lip hn' k) hn' (by positivity) (edge_variance hC hn') hd ht0 ht1

end GraphClustering.Degree
