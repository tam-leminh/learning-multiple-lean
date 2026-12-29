module

public import CycleDiagExpansionBase

/-! The coefficient left by a pairing is the product of its mean entries.
Summing over tags counts each admissible diagram once. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Expansion

open Finset
open scoped Classical

variable {M : ℕ} {τ σ β : Type*} [Fintype τ] [DecidableEq τ]
    {mix : Bool} {k : τ → Order M}

def multiplicity (s : τ → σ) (w : Pts k → β) (d : Tags k mix) : ℝ :=
  (univ.filter fun f : Pts k → Pts k =>
    Function.Involutive f ∧ (∀ a, f a ≠ a ↔ a ∈ marks d) ∧
      (∀ a ∈ marks d, (f a).1 ≠ a.1) ∧ ∀ a, entry s w (f a) = entry s w a).card

theorem multiplicity_eq (s : τ → σ) (w : Pts k → β) (d : Tags k mix) :
    multiplicity s w d =
      ∑ f : Pts k → Pts k, if Valid k mix f ∧ Shared s f ∧
        (∀ a, w (f a) = w a) ∧ agrees d f then 1 else 0 := by
  rw [multiplicity, ← sum_filter]
  have he : (univ.filter fun f : Pts k → Pts k =>
      Function.Involutive f ∧ (∀ a, f a ≠ a ↔ a ∈ marks d) ∧
      (∀ a ∈ marks d, (f a).1 ≠ a.1) ∧ ∀ a, entry s w (f a) = entry s w a) =
      (univ.filter fun f : Pts k → Pts k => Valid k mix f ∧ Shared s f ∧
        (∀ a, w (f a) = w a) ∧ agrees d f) := by
    ext f
    simp only [mem_filter, match_iff]
  rw [he]
  simp only [sum_const, nsmul_eq_mul, mul_one]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def coeffProduct (A : τ → Coordinate ι κ) (w : Pts k → ι × κ) (d : Tags k mix) : ℝ :=
  ∏ i, Multi.coeff (A i).H (A i).offset ((fun x => w ⟨i,x⟩), d i)

def offsets (A : τ → Coordinate ι κ) (w : Pts k → ι × κ) (f : Pts k → Pts k) : ℝ :=
  ∏ i, slotWeight (A i).H (fun x => w ⟨i,x⟩) *
    (∏ x : Slot (k i).val, if f ⟨i,x⟩ = ⟨i,x⟩ then
      (A i).offset (w ⟨i,x⟩).1 (w ⟨i,x⟩).2 else 1) /
        cycleScale ι κ ^ (k i).val

omit [DecidableEq ι] in
theorem coeffProduct_eq (A : τ → Coordinate ι κ) (w : Pts k → ι × κ)
    {d : Tags k mix} {f : Pts k → Pts k} (ha : agrees d f) :
    coeffProduct A w d = offsets A w f := by
  refine prod_congr rfl fun i _ => ?_
  have he : univ \ (d i).val =
      univ.filter (fun x : Slot (k i).val => f ⟨i,x⟩ = ⟨i,x⟩) := by
    ext x
    have hx : f ⟨i,x⟩ ≠ ⟨i,x⟩ ↔ x ∈ (d i).val := ha ⟨i,x⟩
    simp [← hx]
  simp only [Multi.coeff, he, prod_filter]

theorem sum_tags (A : τ → Coordinate ι κ) (s : τ → σ)
    (w : Pts k → ι × κ) (f : Pts k → Pts k) (mix : Bool) :
    (∑ d : Tags k mix, if Valid k mix f ∧ Shared s f ∧
      (∀ a, w (f a) = w a) ∧ agrees d f then coeffProduct A w d else 0) =
    if Valid k mix f ∧ Shared s f then
      (if ∀ a, w (f a) = w a then offsets A w f else 0)
    else 0 := by
  by_cases hf : Valid k mix f
  · obtain ⟨d,hd⟩ := valid_agrees hf
    rw [sum_eq_single d]
    · simp [hf,hd,coeffProduct_eq A w hd, ite_and]
    · intro e _ he
      exact ite_eq_right fun h => he (agrees_unique h.2.2.2 hd)
    · simp
  · simp [hf]

theorem sum_weights (A : τ → Coordinate ι κ) (s : τ → σ)
    (k : τ → Order M) (mix : Bool) :
    (∑ w : Pts k → ι × κ, ∑ d : Tags k mix, coeffProduct A w d * multiplicity s w d) =
      ∑ f : Pts k → Pts k, if Valid k mix f ∧ Shared s f then raw A k f else 0 := by
  simp only [multiplicity_eq, mul_sum, mul_ite, mul_one, mul_zero]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp only [sum_tags]
  split
  · rfl
  · simp

end GraphClustering.Cycle.Diag.Expansion
end
