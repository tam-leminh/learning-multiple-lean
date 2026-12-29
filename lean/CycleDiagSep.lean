module

public import CycleDiagSepWeight

/-! Appendix P. Exact product formula when an involution cannot cross
between two trace subfamilies, with prescribed broken and unbroken traces.
The second formula includes all choices of the coordinate labels. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Finset
open scoped Classical

variable {τ τ₁ τ₂ : Type} [Fintype τ] [DecidableEq τ] [Fintype τ₁] [DecidableEq τ₁]
  [Fintype τ₂] [DecidableEq τ₂] {σ ι κ : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

namespace Sep

def selected {M : ℕ} (A : τ → Coordinate ι κ) (s : τ → σ) (mask : τ → Prop)
    (k : τ → Order M) (f : Maps k) : ℝ :=
  if Test s mask k f then term A k f else 0

def separated {M : ℕ} (A : τ → Coordinate ι κ) (s : τ → σ) (e : τ₁ ⊕ τ₂ ≃ τ)
    (mask : τ → Prop) (k : τ → Order M) (f : Maps k) : ℝ :=
  if Valid k false f ∧ Shared s f ∧ Separate e k f ∧
    ∀ i, ((∃ x c, Break k f c ⟨i,x⟩) ↔ mask i) then term A k f else 0

theorem sum_maps {M : ℕ} (A : τ → Coordinate ι κ) (s : τ → σ) (e : τ₁ ⊕ τ₂ ≃ τ)
    (mask : τ → Prop) (k : τ → Order M) :
    ∑ f, separated A s e mask k f =
      (∑ g, selected (A ∘ l e) (s ∘ l e) (mask ∘ l e) (k ∘ l e) g) *
      (∑ u, selected (A ∘ r e) (s ∘ r e) (mask ∘ r e) (k ∘ r e) u) := by
  let G := selected (A ∘ l e) (s ∘ l e) (mask ∘ l e) (k ∘ l e)
  let U := selected (A ∘ r e) (s ∘ r e) (mask ∘ r e) (k ∘ r e)
  have h := Fintype.sum_of_injective (combine e k) (combine_injective e k)
    (fun F => G F.1 * U F.2) (separated A s e mask k)
  rw [← h, Fintype.sum_prod_type, sum_mul]
  · simp only [G, U, mul_sum]
  · intro f hf
    exact ite_eq_right fun h => hf (mem_range_combine e k h.2.2.1)
  · intro F
    unfold G U separated selected
    rw [term_combine]
    symm
    refine if_mul_iff ?_
    simpa only [separate_combine, true_and, Test] using test_combine e s mask k F

end Sep

open GraphClustering.Cycle.Diag.Sep

/-- Factor the diagram total over the two sides of the given equivalence. -/
theorem total_sep (M : ℕ) (A : τ → Coordinate ι κ) (s : τ → σ)
    (e : τ₁ ⊕ τ₂ ≃ τ) (mask : τ → Prop) :
    total M false A s (fun k f =>
      (∀ a, (e.symm (f a).1).isLeft = (e.symm a.1).isLeft) ∧
      ∀ i, ((∃ x c, Break k f c ⟨i,x⟩) ↔ mask i)) =
    total M false (A ∘ e ∘ Sum.inl) (s ∘ e ∘ Sum.inl)
      (fun k f => ∀ i, ((∃ x c, Break k f c ⟨i,x⟩) ↔ mask (e (.inl i)))) *
    total M false (A ∘ e ∘ Sum.inr) (s ∘ e ∘ Sum.inr)
      (fun k f => ∀ i, ((∃ x c, Break k f c ⟨i,x⟩) ↔ mask (e (.inr i)))) := by
  have h := sum_split e
    (fun k : τ → Order M => ∑ f, separated A s e mask k f)
    (fun k => ∑ f, selected (A ∘ l e) (s ∘ l e) (mask ∘ l e) k f)
    (fun k => ∑ f, selected (A ∘ r e) (s ∘ r e) (mask ∘ r e) k f)
    (sum_maps A s e mask)
  convert h using 1
  · unfold total separated Separate
    refine sum_congr rfl fun k _ => sum_congr rfl fun f _ => ?_
    split_ifs <;> rfl
  · unfold total selected Test
    congr 1 <;> refine sum_congr rfl fun k _ => sum_congr rfl fun f _ => ?_
    all_goals split_ifs <;> first | rfl | contradiction

/-- The product formula also holds for a linear combination of coordinates,
with one independently summed label per trace. -/
theorem total_sep_labels {I : Type*} [Fintype I] (M : ℕ) (A : I → Coordinate ι κ)
    (s : I → σ) (b : I → ℝ) (e : τ₁ ⊕ τ₂ ≃ τ) (mask : τ → Prop) :
    (∑ labels : τ → I, (∏ i, b (labels i)) *
      total M false (A ∘ labels) (s ∘ labels) (fun k f =>
        (∀ a, (e.symm (f a).1).isLeft = (e.symm a.1).isLeft) ∧
        ∀ i, ((∃ x c, Break k f c ⟨i,x⟩) ↔ mask i))) =
    (∑ labels : τ₁ → I, (∏ i, b (labels i)) *
      total M false (A ∘ labels) (s ∘ labels)
        (fun k f => ∀ i, ((∃ x c, Break k f c ⟨i,x⟩) ↔ mask (e (.inl i))))) *
    (∑ labels : τ₂ → I, (∏ i, b (labels i)) *
      total M false (A ∘ labels) (s ∘ labels)
        (fun k f => ∀ i, ((∃ x c, Break k f c ⟨i,x⟩) ↔ mask (e (.inr i))))) := by
  refine sum_split e _ _ _ ?_
  intro labels
  rw [prod_split e, total_sep, mul_mul_mul_comm]
  rfl

end GraphClustering.Cycle.Diag
end
