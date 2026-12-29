module
public import CycleSharpPosition
public import CycleSharpNetCount
public import CycleDiagBlock

/-! Count broken incidences before grouping them into row and column components. -/
@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset
open scoped Classical
variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M : ℕ}

theorem sharp_ends (k : τ → Order M) (f : Pts k → Pts k) (b : Bool) :
    ends k f b =
      (univ.filter fun a => Break k f false a ∧ (f a = a ↔ b = true)).card +
      (univ.filter fun a => Break k f true a ∧ (f a = a ↔ b = true)).card := by
  simp only [ends, card_filter, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

theorem sharp_excess_eq (k : τ → Order M) (f : Pts k → Pts k)
    {mix : Bool} (hv : Valid k mix f) (hr : Residual k f)
    (u : Pieces (mate k false) f) (v : Pieces (mate k true) f) :
    2*P k f - R k f - 3*(u.longLoops+v.longLoops) + R k f +
      3*(u.longLoops+v.longLoops) = 2*P k f := by
  have hm := ends_true hv hr
  have hn := ends_false hv hr
  rw [sharp_ends] at hm hn
  have h₀ := u.longLoops_bound (mate_inv k false) hv.inv
  have h₁ := v.longLoops_bound (mate_inv k true) hv.inv
  simp only [Break, Bool.false_eq_true, iff_false, iff_true, ne_eq] at hm hn h₀ h₁
  omega

end GraphClustering.Cycle.Diag
end
