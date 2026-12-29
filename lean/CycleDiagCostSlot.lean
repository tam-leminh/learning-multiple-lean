module

public import CycleDiagCostMean

/-! Per-position estimate after multiplying row, column and
normalization factors. A noise position is charged only for actual
breaks. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset
open scoped Classical

variable {C n m L : ℝ}

private theorem moved_index (hC : 1 ≤ C) (hn : 0 < n) (hm : 0 < m)
    (ha : n ≤ C*m) (b : Prop) [Decidable b] :
    (if b then C * m^((1:ℝ)/6) else m^((1:ℝ)/4)) ≤
      m^((1:ℝ)/4) * (if b then C^4 * n^(-(1:ℝ)/12) else 1) := by
  by_cases hb : b
  · rw [ite_eq_left hb, ite_eq_left hb]
    exact broken_noise_cost hC hn hm ha
  · simp [hb]

theorem moved_slot (hC : 1 ≤ C) (hn : 0 < n) (hm : 0 < m)
    (ha : n ≤ C*m) (b c : Prop) [Decidable b] [Decidable c] :
    (Real.sqrt (n*m))^(-(1:ℝ)/2) *
      (if b then C * n^((1:ℝ)/6) else n^((1:ℝ)/4)) *
      (if c then C * m^((1:ℝ)/6) else m^((1:ℝ)/4)) ≤
      (if b then C^4 * n^(-(1:ℝ)/12) else 1) *
        (if c then C^4 * n^(-(1:ℝ)/12) else 1) := by
  have hc := zero_le_one.trans hC
  have h₁ := moved_index hC hn hn (le_mul_of_one_le_left hn.le hC) b
  have h₂ := moved_index hC hn hm ha c
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
    (by split <;> positivity) (by split <;> positivity)).trans_eq ?_
  conv_rhs =>
    rw [← one_mul (_ * _)]
    lhs
    rw [← slot_cancel hn hm]
  ac_rfl

variable {τ ι κ : Type*} [DecidableEq τ] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {M : ℕ}

omit [DecidableEq τ] [DecidableEq ι] in
private theorem index_cost_nonneg {α : Type*} [DecidableEq α]
    (t : α → τ) (m f : α → α) (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ)
    (hC : 1 ≤ C) (hL : 1 ≤ L) (a : α) :
    0 ≤ slotCost t m f H X C L a := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  unfold slotCost
  split_ifs <;> positivity

def positionCost (A : τ → Coordinate ι κ) (k : τ → Order M) (f : Pts k → Pts k)
    (C L : ℝ) (a : Pts k) : ℝ :=
  (if f a = a then Real.sqrt (A a.1).ν else cycleScale ι κ ^ (-(1:ℝ)/2)) *
    slotCost Sigma.fst (mate k false) f (fun i => (A i).H) (fun i => (A i).X) C L a *
    slotCost Sigma.fst (mate k true) f (fun _ => (1 : Matrix κ κ ℝ))
      (fun i => (A i).U) C L a

omit [DecidableEq ι] in
theorem position_cost_nonneg (hC : 1 ≤ C) (hL : 1 ≤ L)
    (A : τ → Coordinate ι κ) (k : τ → Order M) (f : Pts k → Pts k) (a : Pts k) :
    0 ≤ positionCost A k f C L a := by
  exact mul_nonneg (mul_nonneg (by unfold cycleScale; split <;> positivity)
    (index_cost_nonneg _ _ _ _ _ hC hL a)) (index_cost_nonneg _ _ _ _ _ hC hL a)

theorem position_cost_le (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hn : 0 < (Fintype.card ι : ℝ)) (hm : 0 < (Fintype.card κ : ℝ))
    (ha : Aspect ι κ C) (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i))
    (k : τ → Order M) (f : Pts k → Pts k) (a : Pts k) :
    positionCost A k f C L a ≤ Real.sqrt (max 1 |(A a.1).level|) *
      (incidenceCost k f (C^4) L (Fintype.card ι) false a *
        incidenceCost k f (C^4) L (Fintype.card ι) true a) := by
  by_cases hf : f a = a
  · simp only [positionCost, slotCost, incidenceCost, Break, hf, ite_true]
    exact fixed_slot hC hL hn hm ha (hA a.1) _ _
  · have h₀ := position_cost_nonneg hC hL A k f a
    refine (le_mul_of_one_le_left h₀ (Real.one_le_sqrt.mpr (le_max_left 1 |(A a.1).level|))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simp only [positionCost, slotCost, incidenceCost, Break, hf, ite_false]
    exact moved_slot hC hn hm ha.lower _ _

end GraphClustering.Cycle.Diag
end
