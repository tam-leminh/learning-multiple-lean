module

public import PathPatternCostAverage
public import DegreeMass

/-! Appendix N, Lean Lemma 18, Step 3. Instantiate the independent vertex
averages with the auxiliary propensity distribution on the enlarged box. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree

namespace GraphClustering.Path.Pattern

variable {ℓ : ℕ} {δ R t C B : ℝ} {η : Param ℓ}

def scaledRate (η : Param ℓ) (t : ℝ) (i : Fin ℓ) : ℝ :=
  t * η.2 i / Real.sqrt (mean η)

/-- The product for one edge equals the unperturbed rate times the
squared interaction cap. -/
theorem scaledRate_edge (hD : 0 ≤ mean η) (i j : Fin ℓ) (n : ℕ) :
    scaledRate η t i * scaledRate η t j / n =
      η.2 i * η.2 j / (mean η * n) * t ^ 2 := by
  unfold scaledRate
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt hD]
  ring

theorem scaledRate_second (hD : 0 ≤ mean η) (t : ℝ) :
    (∑ i, η.1 i * scaledRate η t i ^ 2) = cg η * t ^ 2 := by
  unfold cg scaledRate
  rw [div_eq_mul_inv _ (mean η), sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [div_pow, Real.sq_sqrt hD]
  ring

/-- Sufficient lower bound on the constant for all parameters in the box. -/
def parameterConstant (δ R B : ℝ) : ℝ := max 2 (max (R / Real.sqrt δ) (1 / B))

theorem parameters_of_box (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hB : 0 < B) (hB' : B ≤ 1)
    (hcg : cg η * t ^ 2 ≤ B) (hC : parameterConstant δ R B ≤ C) :
    Parameters η.1 (scaledRate η t) C B := by
  obtain ⟨h2, hC', hC''⟩ := (show 2 ≤ C ∧ R / Real.sqrt δ ≤ C ∧ 1 / B ≤ C by
    simpa only [parameterConstant, max_le_iff] using hC)
  have hd : δ ≤ mean η := by
    calc
      δ = ∑ i, η.1 i * δ := by rw [← sum_mul, hη.total, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate i) (hδ.le.trans (hη.weight i))
  refine ⟨fun i => hδ.le.trans (hη.weight i), hη.total,
    fun i => div_nonneg (mul_nonneg ht (hδ.le.trans (hη.rate i))) (Real.sqrt_nonneg _),
    ?_, (scaledRate_second (hδ.le.trans hd) _).trans_le hcg,
    h2, hB', (div_le_iff₀ hB).mp hC''⟩
  intro i
  have hi := hδ.le.trans (hη.rate i)
  exact le_trans (div_le_div₀ (hi.trans (hη.rate_le i))
    ((mul_le_of_le_one_left hi ht').trans (hη.rate_le i))
    (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hd)) hC'

/-- The common cap in Step 1 obeys both bounds needed in Step 3. -/
def interactionCap (η : Param ℓ) (B : ℝ) : ℝ :=
  min 1 (Real.sqrt (B / cg η))

theorem cap_bounds [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (hB : 0 < B) :
    0 < interactionCap η B ∧ interactionCap η B ≤ 1 ∧ cg η * interactionCap η B ^ 2 ≤ B := by
  have hc := cg_pos hδ hη
  have hx := div_pos hB hc
  have ht : 0 < interactionCap η B := lt_min one_pos (Real.sqrt_pos.mpr hx)
  refine ⟨ht, min_le_left _ _, ?_⟩
  rw [mul_comm, ← le_div_iff₀ hc]
  exact (pow_le_pow_left₀ ht.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hx.le)

theorem parameters_at_cap [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (hB : 0 < B) (hB' : B ≤ 1) (hC : parameterConstant δ R B ≤ C) :
    Parameters η.1 (scaledRate η (interactionCap η B)) C B := by
  obtain ⟨h0, h1, h2⟩ := cap_bounds hδ hη hB
  exact parameters_of_box hδ hη h0.le h1 hB hB' h2 hC

variable [NeZero ℓ] {ρ τ : ℝ}

/-- A common choice for the bounds on scaled propensities, the correction
on repeated edges and the cost of dropping the interaction at a mark. -/
def uniformCost (δ R B ρ : ℝ) : ℝ :=
  max (parameterConstant δ R B) (max 3 (max (3 * R / B) (R ^ 2 / δ / ρ)))

theorem interaction_le_cap (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hcg : cg η * τ ^ 2 ≤ B) :
    |τ| ≤ interactionCap η B := by
  refine le_min ht ?_
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, le_div_iff₀ (cg_pos hδ hη), mul_comm]
  exact hcg

theorem mark_cost (hδ : 0 < δ) (hη : InBox δ R η) (hB : 0 < B)
    (hC : uniformCost δ R B ρ ≤ C) : 3 ≤ interactionCap η B ^ 2 * C := by
  have hc := cg_pos hδ hη
  have hcg : cg η ≤ R := by
    unfold cg
    rw [div_le_iff₀ (mean_pos hδ hη), mean, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sq, mul_left_comm R]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hη.rate_le i) (hδ.le.trans (hη.rate i)))
      (hδ.le.trans (hη.weight i))
  simp only [uniformCost, max_le_iff] at hC
  unfold interactionCap
  rcases le_total 1 (Real.sqrt (B / cg η)) with h | h
  · rw [min_eq_left h, one_pow, one_mul]
    exact hC.2.1
  rw [min_eq_right h, Real.sq_sqrt (div_pos hB hc).le, div_mul_eq_mul_div,
    le_div_iff₀ hc, mul_comm B]
  exact le_trans (mul_le_mul_of_nonneg_left hcg (by norm_num))
    ((div_le_iff₀ hB).mp hC.2.2.1)

/-- Simultaneous hypotheses for the conditional edge estimates and the
propensity average. The constant is independent of the size of the graph. -/
theorem comparison_inputs (hδ : 0 < δ) (hη : InBox δ R η) (hρ : 0 < ρ)
    (ht : |τ| ≤ 1 - ρ) (hcg : cg η * τ ^ 2 ≤ B) (hB : 0 < B) (hB' : B ≤ 1)
    (hC : uniformCost δ R B ρ ≤ C) :
    let D := mean η
    let h := fun i => η.2 i / D
    let t := interactionCap η B
    0 ≤ D ∧ (∀ i, 0 ≤ h i) ∧ t ≤ 1 ∧ |τ| ≤ t ∧ 0 ≤ C ∧ 3 ≤ t^2*C ∧
      (∀ i j, D * h i * h j ≤ (1-|τ|)*C) ∧
      Parameters η.1 (fun i => t * Real.sqrt D * h i) C B := by
  have hd : δ ≤ mean η := by
    calc
      δ = ∑ i, η.1 i * δ := by rw [← sum_mul, hη.total, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate i) (hδ.le.trans (hη.weight i))
  have hD := hδ.trans_le hd
  have hmark := mark_cost hδ hη hB hC
  simp only [uniformCost, max_le_iff] at hC
  have hC' : 0 ≤ C := le_trans (by norm_num) hC.2.1
  refine ⟨hD.le, fun i => div_nonneg (hδ.le.trans (hη.rate i)) hD.le,
    (cap_bounds hδ hη hB).2.1, interaction_le_cap hδ hη (by linarith) hcg,
    hC', hmark, ?_, ?_⟩
  · intro i j
    have hnum : η.2 i * η.2 j ≤ R ^ 2 := by
      rw [sq]
      have hj := hδ.le.trans (hη.rate j)
      exact mul_le_mul (hη.rate_le i) (hη.rate_le j) hj (hj.trans (hη.rate_le j))
    rw [mul_div_cancel₀ _ hD.ne', ← mul_div_assoc]
    refine (div_le_div₀ (sq_nonneg _) hnum hδ hd).trans ?_
    refine ((div_le_iff₀ hρ).mp hC.2.2.2).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hC'
  · have he : (fun i => interactionCap η B * Real.sqrt (mean η) * (η.2 i / mean η)) =
        scaledRate η (interactionCap η B) := by
      funext i
      have hpos := Real.sqrt_pos.mpr hD
      unfold scaledRate
      field_simp
      rw [Real.sq_sqrt hD.le, mul_right_comm]
    rw [he]
    exact parameters_at_cap hδ hη hB hB' hC.1

end GraphClustering.Path.Pattern
end
