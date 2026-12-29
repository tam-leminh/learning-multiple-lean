module

public import CycleDiagSepTests

/-! Factorization of each diagram's numerical weight, including the sum
over shared slot labels, the shift factors and all normalizations. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Sep

open Finset
open scoped Classical

variable {M : ℕ} {τ τ₁ τ₂ : Type}
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

variable {k : τ → Order M} {p : τ₁ → τ} {f : Maps k} {g : Maps (k ∘ p)}

def factor [DecidableEq τ] (A : τ → Coordinate ι κ) (k : τ → Order M)
    (f : Maps k) (w : Pts k → ι × κ) (i : τ) : ℝ :=
  slotWeight (A i).H (fun x : Slot (k i).val => w ⟨i,x⟩) *
    (∏ x : Slot (k i).val, if f ⟨i,x⟩ = ⟨i,x⟩ then
      (A i).offset (w ⟨i,x⟩).1 (w ⟨i,x⟩).2 else 1) /
      cycleScale ι κ ^ (k i).val

theorem factor_push [DecidableEq τ] [DecidableEq τ₁] (A : τ → Coordinate ι κ)
    (w : Pts k → ι × κ) (hp : Function.Injective p)
    (hf : ∀ a, f (push k p a) = push k p (g a)) (i : τ₁) :
    factor A k f w (p i) = factor (A ∘ p) (k ∘ p) g (w ∘ push k p) i := by
  have hpoint (x : Slot ((k ∘ p) i).val) :
      (⟨p i,x⟩ : Pts k) = push k p ⟨i,x⟩ := rfl
  simp only [factor, hpoint, fixed_push hp hf, Function.comp_apply]

variable (e : τ₁ ⊕ τ₂ ≃ τ) (A : τ → Coordinate ι κ) (k : τ → Order M) (F : MapPair e k)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem invariant_combine (w : Pts k → ι × κ) :
    (∀ a, w (combine e k F a) = w a) ↔
    (∀ a, (w ∘ push k (l e)) (F.1 a) = (w ∘ push k (l e)) a) ∧
    (∀ a, (w ∘ push k (r e)) (F.2 a) = (w ∘ push k (r e)) a) := by
  rw [slot_all e k]
  simp only [combine_l, combine_r, Function.comp_apply]

variable [Fintype τ] [DecidableEq τ] [Fintype τ₁] [DecidableEq τ₁]
  [Fintype τ₂] [DecidableEq τ₂]

theorem factor_prod (w : Pts k → ι × κ) :
    ∏ i, factor A k (combine e k F) w i =
    (∏ i, factor (A ∘ l e) (k ∘ l e) F.1 (w ∘ push k (l e)) i) *
    (∏ i, factor (A ∘ r e) (k ∘ r e) F.2 (w ∘ push k (r e)) i) := by
  rw [prod_split e]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun i _ => factor_push A w (inj_l e) (combine_l e k F) i)
    (prod_congr rfl fun i _ => factor_push A w (inj_r e) (combine_r e k F) i)

theorem if_mul_iff {a b : ℝ} {p q t : Prop} [Decidable p] [Decidable q] [Decidable t]
    (h : t ↔ p ∧ q) :
    (if t then a * b else 0) = (if p then a else 0) * (if q then b else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [h,hp,hq]

variable [DecidableEq ι]

def weighted (A : τ → Coordinate ι κ)
    (k : τ → Order M) (f : Maps k) (w : Pts k → ι × κ) : ℝ :=
  if ∀ a, w (f a) = w a then ∏ i, factor A k f w i else 0

theorem raw_combine :
    raw A k (combine e k F) =
      raw (A ∘ l e) (k ∘ l e) F.1 * raw (A ∘ r e) (k ∘ r e) F.2 := by
  refine sum_split (slots e k) (weighted A k (combine e k F))
    (weighted (A ∘ l e) (k ∘ l e) F.1) (weighted (A ∘ r e) (k ∘ r e) F.2) ?_
  intro w
  simp only [weighted, factor_prod]
  exact if_mul_iff (invariant_combine e k F w)

theorem term_combine :
    term A k (combine e k F) =
      term (A ∘ l e) (k ∘ l e) F.1 * term (A ∘ r e) (k ∘ r e) F.2 := by
  unfold term
  rw [prod_split e, raw_combine, mul_mul_mul_comm]
  rfl

end GraphClustering.Cycle.Diag.Sep
end
