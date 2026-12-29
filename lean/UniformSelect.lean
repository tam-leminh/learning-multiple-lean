module

public import UniformDyadicCost
public import GraphQuantile

/-! An arithmetic expression for each component of a one-hot draw.
Two comparisons implement the half-open interval convention,
including empty intervals at zero-probability labels. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDyadic

open Finset NetEval GraphSample
variable {ℓ : ℕ}

def selectInput (q : Fin ℓ → ℝ) (u : ℝ) : Option (Fin ℓ) → ℝ
  | none => u
  | some j => q j

def cumulative (S : Finset (Fin ℓ)) : Expr (Option (Fin ℓ)) :=
  sumExpr ℓ (fun j => if j ∈ S then .var (some j) else .zero)

def selectExpr (i : Fin ℓ) : Expr (Option (Fin ℓ)) :=
  .branch (cumulative (Iio i)) (.var none)
    (.branch (cumulative (Iic i)) (.var none) .zero .one) .zero

def selectCost (ℓ : ℕ) : ℕ := 4*ℓ+9

private theorem cumulative_ops (S : Finset (Fin ℓ)) : (cumulative S).ops ≤ ℓ * (1+1) + 1 := by
  apply sumExpr_ops
  intro i
  split <;> exact le_rfl

theorem selectExpr_ops (i : Fin ℓ) : (selectExpr i).ops ≤ selectCost ℓ := by
  simp only [selectExpr, Expr.ops, selectCost]
  have := cumulative_ops (Iio i)
  have := cumulative_ops (Iic i)
  omega

private theorem cumulative_safe (x : Option (Fin ℓ) → ℝ) (S : Finset (Fin ℓ)) :
    (cumulative S).safe x := by
  apply sumExpr_safe
  intro i
  split <;> trivial

theorem selectExpr_safe (x : Option (Fin ℓ) → ℝ) (i : Fin ℓ) : (selectExpr i).safe x :=
  ⟨cumulative_safe x _, trivial, ⟨cumulative_safe x _, trivial, trivial, trivial⟩, trivial⟩

private theorem cumulative_eval (q : Fin ℓ → ℝ) (u : ℝ) (S : Finset (Fin ℓ)) :
    (cumulative S).eval (selectInput q u) = ∑ j ∈ S, q j := by
  have hf : univ.filter (fun j => j ∈ S) = S := by ext; simp
  simp only [cumulative, sumExpr_eval, apply_ite (Expr.eval _), Expr.eval,
    selectInput, ← sum_filter, hf]

theorem selectExpr_eval [NeZero ℓ] {q : Fin ℓ → ℝ} {u : ℝ}
    (hq : ∀ i, 0 ≤ q i) (ht : ∑ i, q i = 1) (hu : u ∈ Set.Ico (0:ℝ) 1) (i : Fin ℓ) :
    (selectExpr i).eval (selectInput q u) = if sample q u = i then 1 else 0 := by
  have he : sample q u = i ↔ left q i ≤ u ∧ u < right q i := by
    refine ⟨fun h => ?_, fun hi => sample_eq hq hi⟩
    obtain ⟨j,hj⟩ := strip_cover ht hu
    rw [← h, sample_eq hq hj]
    exact hj
  simp only [selectExpr, Expr.eval, cumulative_eval, selectInput, he, left, right]
  by_cases h : ∑ j ∈ Iio i, q j ≤ u
  · by_cases h' : ∑ j ∈ Iic i, q j ≤ u
    · simp [h,h',not_lt.mpr h']
    · simp [h,h',lt_of_not_ge h']
  · simp [h]

end GraphClustering.UniformDyadic
