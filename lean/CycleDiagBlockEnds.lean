module

public import CycleDiagBlockPair

/-! Counting ends with multiplicity. A block of length one contributes
both incident ends. Noise blocks occur in pairs of equal length. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.Cycle.Diag.Cut

variable {τ : Type*} {M : ℕ} {k : τ → Order M} {f : Pts k → Pts k} {mix : Bool}
    {D : Layout k f}

private def mark (f : Pts k → Pts k) (t d : Bool) (a : Pts k) : ℕ :=
  if broken f d a ∧ (f a = a ↔ t = true) then 1 else 0

variable [Fintype τ] [DecidableEq τ]

private theorem ends_by_points (f : Pts k → Pts k) (t : Bool) :
    ends k f t = ∑ a, (mark f t true a + mark f t false a) := by
  rw [ends, card_filter, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  cases ha : a.2.2 <;> simp [mark, broken, color, ha, add_comm]

namespace Layout.Pairing
variable (Q : D.Pairing)

private theorem ends_at (hv : Valid k mix f) (t : Bool) (b : Blocks D.d) :
    (∑ i : Fin (D.len b), (mark f t true (D.point b i.val) +
        mark f t false (D.point b i.val))) =
      2 * (if Q.partner b = b ↔ t = true then 1 else 0) := by
  let s : Fin (D.len b) := ⟨0,D.positive b⟩
  let e : Fin (D.len b) := ⟨D.len b-1, by have := D.positive b; omega⟩
  have hs (i : Fin (D.len b)) : broken f true (D.point b i.val) ↔ i = s :=
    ((D.run b).incoming i.isLt).trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have he (i : Fin (D.len b)) : broken f false (D.point b i.val) ↔ i = e :=
    ((D.run b).outgoing i.isLt).trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hq (i : Fin (D.len b)) := Q.fixed_at hv b i.isLt
  simp only [mark,hs,he,hq,sum_add_distrib]
  by_cases h : Q.partner b = b ↔ t = true <;> simp [h]

theorem ends_eq (hv : Valid k mix f) (t : Bool) :
    ends k f t = 2 * (univ.filter fun b => Q.partner b = b ↔ t = true).card := by
  rw [ends_by_points]
  let F (a : Pts k) := mark f t true a + mark f t false a
  change (∑ a, F a) = _
  rw [← Equiv.sum_comp (Equiv.ofBijective D.read D.read_bijective) F,
    Fintype.sum_sigma, card_filter, mul_sum]
  exact sum_congr rfl (fun b _ => Q.ends_at hv t b)

theorem fixed_card (hv : Valid k mix f) :
    (univ.filter fun b => Q.partner b = b).card = R k f := by
  unfold R
  rw [Q.ends_eq hv]
  simp

private theorem nonfixed_even {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → α} (hp : Function.Involutive p) :
    ∃ r, (univ.filter fun x => p x ≠ x).card = 2*r := by
  let idn := Fintype.equivFin α
  let A := univ.filter fun x => idn x < idn (p x)
  let B := univ.filter fun x => idn (p x) < idn x
  have hab : A.image p = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      simp only [B, mem_filter, mem_univ, true_and, hp x]
      exact (mem_filter.mp hx).2
    · intro hy
      refine mem_image.mpr ⟨p y,mem_filter.mpr ⟨mem_univ _,?_⟩,hp y⟩
      rw [hp y]
      exact (mem_filter.mp hy).2
  have hd : Disjoint A B := disjoint_left.mpr fun _ h₁ h₂ =>
    ((mem_filter.mp h₁).2.not_ge (mem_filter.mp h₂).2.le)
  have he : (univ.filter fun x => p x ≠ x) = A ∪ B := by
    ext x
    simp [A, B, ne_comm]
  refine ⟨A.card,?_⟩
  rw [he, card_union_of_disjoint hd, ← hab, card_image_of_injective _ hp.injective, two_mul]

theorem moved_card (hv : Valid k mix f) :
    (univ.filter fun b => Q.partner b ≠ b).card = 2 * P k f := by
  have h : ends k f false = 2 * (univ.filter fun b => Q.partner b ≠ b).card :=
    by simpa using Q.ends_eq hv false
  obtain ⟨r,hr⟩ := nonfixed_even (Q.inv hv)
  unfold P
  rw [h, hr]
  omega

end Layout.Pairing
end GraphClustering.Cycle.Diag.Cut
end
