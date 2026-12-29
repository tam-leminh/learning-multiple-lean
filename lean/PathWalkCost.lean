module

public import PathWalkCostRoute
public import PathWalkMarginal

/-! Appendix N, Lean Lemma 18, Step 3. The cost of one actual tuple, before
summing over any relabellings. The expectation is under the full graph
law. Only the auxiliary factor needs a locality hypothesis. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset Cost
open scoped Classical

variable {K n L ℓ : ℕ} {δ R ρ C B τ : ℝ} {η : Param ℓ}

theorem Cost.size_bound (hδ : 0 < δ) (hρ : 0 < ρ) (ht : |τ| ≤ 1 - ρ)
    (hC : Pattern.uniformCost δ R B ρ ≤ C) (hn' : 2*C ≤ n) :
    2*R^2/δ ≤ n := by
  have hρ' : ρ ≤ 1 := by linarith [abs_nonneg τ]
  simp only [Pattern.uniformCost, max_le_iff] at hC
  have h : R^2/δ ≤ C :=
    ((le_div_iff₀ hρ).mpr (mul_le_of_le_one_right (by positivity) hρ')).trans hC.2.2.2
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans hn'

theorem Cost.avg_upper {F G : (Fin n → Label ℓ) → Graph n → ℝ}
    (h : ∀ x g, Upper g → F x g = G x g) :
    avg η τ F = avg η τ G := by
  unfold avg edgeAvg
  refine sum_congr rfl fun x _ => congrArg (_ * ·) (sum_congr rfl fun g _ => ?_)
  by_cases hg : (∏ e, coin (edgeRate η τ x e) (g e)) = 0
  · rw [hg, zero_mul, zero_mul]
  · rw [h x g (graph_support η τ x g hg)]

variable [NeZero ℓ] {p : Fin K → Seg n L} {o : Option (Fin n)}
    {a : Mask K} {t : Fin K → ℝ} {F : (Fin n → Label ℓ) → Graph n → ℝ}

/-- Uniform over the joint bounded factor F and all path lengths.
The denominator pays once for every different edge, including extra edges. -/
theorem tuple_cost
    (hδ : 0 < δ) (hη : InBox δ R η) (hρ : 0 < ρ)
    (ht : |τ| ≤ 1 - ρ) (hcg : cg η * τ ^ 2 ≤ B) (hB : 0 < B) (hB' : B ≤ 1)
    (hC : Pattern.uniformCost δ R B ρ ≤ C) (hn : 0 < n) (hn' : 2*C ≤ n)
    (hK : 0 < K) (hp : Good p o a) (hq : ∀ k, |t k| ≤ Pattern.interactionCap η B)
    (hloc : Local p F) (hF : ∀ x g, Upper g → |F x g| ≤ C) :
    |avg η τ (fun x g => F x g * indicator g p o a * ∏ k, weight η x g (t k) (p k))| ≤
      Pattern.costConstant C (1+2*K) ^ (excess p o a+1) *
        B ^ (edges p o a).card / (n:ℝ) ^ (edges p o a).card := by
  obtain ⟨hD, hh, ht1, ht2, hc, hc', hbase, par⟩ :=
    Pattern.comparison_inputs hδ hη hρ ht hcg hB hB' hC
  have he := end_marked p o
  obtain ⟨G, hav, hloc', hG⟩ := avg_walkExpectation hδ hη (ht2.trans ht1)
    (size_bound hδ hρ ht hC hn') (place p o) (support p o a) (marks p o)
    (route p o a) (added p o a) (fun _ _ j => t j.1) F (support_lt hp)
    (fun x g g' hg hg' h => hloc x g g' hg hg'
      (fun e he' => h e (he'.imp (@he _) (@he _)))) hF
  have hb := Pattern.walk_edge_bound hD hh ht1 ht2 hc hc' hbase hn hn'
    (q := fun _ _ j => t j.1) (fun _ _ j => hq j.1)
    (route_coverage p o a) (added_marked p o a) hloc' hG
  have hv : Fintype.card (V p o) ≤ n := by
    simpa using Fintype.card_le_of_injective (place p o) (place p o).injective
  have h := Pattern.embedding_bound hn hv par (connected hK hp)
    (unmarked_degree p o a) (marks_card p o) (Pattern.repeatedUnmarked_subset _ _)
    (ht2.trans ht1) hb
  rw [rank_support, support_card, ← hav] at h
  apply le_trans _ h
  refine le_of_eq (congrArg abs (avg_upper fun x g hg => ?_))
  rw [indicator_product hp, weight_product hp η (mean_pos hδ hη) t x hg]

end GraphClustering.Path.Walk
end
