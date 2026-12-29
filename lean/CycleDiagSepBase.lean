module

public import CycleDiag

/-! Splitting the slots of a family of traces along a partition of its index
set. The permitted maps on slots are exactly the two independent maps. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Sep

open Finset
open scoped Classical

section Sum

variable {α β γ δ : Type*} (e : α ⊕ β ≃ γ)

theorem all_iff (p : γ → Prop) :
    (∀ x, p x) ↔ (∀ a, p (e (.inl a))) ∧ (∀ b, p (e (.inr b))) :=
  by rw [← Equiv.forall_congr_right e, Sum.forall]

variable [Fintype α] [Fintype β] [Fintype γ]

theorem prod_split (p : γ → ℝ) :
    ∏ x, p x = (∏ a, p (e (.inl a))) * ∏ b, p (e (.inr b)) := by
  rw [← e.prod_comp p, Fintype.prod_sum_type]

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype δ]

/-- Split a sum over all assignments. Used successively for matrix entries,
trace orders, and coefficient labels. -/
theorem sum_split (F : (γ → δ) → ℝ) (G : (α → δ) → ℝ) (H : (β → δ) → ℝ)
    (h : ∀ f, F f = G (f ∘ e ∘ Sum.inl) * H (f ∘ e ∘ Sum.inr)) :
    ∑ f, F f = (∑ g, G g) * ∑ k, H k := by
  let E := (e.symm.arrowCongr (Equiv.refl δ)).trans (Equiv.sumArrowEquivProdArrow α β δ)
  calc
    _ = ∑ f, G (E f).1 * H (E f).2 := sum_congr rfl fun f _ => h f
    _ = ∑ p : (α → δ) × (β → δ), G p.1 * H p.2 := E.sum_comp (fun p => G p.1 * H p.2)
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_mul]
      simp only [mul_sum]

end Sum

variable {M : ℕ} {τ τ₁ τ₂ : Type}

def push (k : τ → Order M) (p : τ₁ → τ) (a : Pts (k ∘ p)) : Pts k :=
  ⟨p a.1, a.2⟩

theorem push_inj (k : τ → Order M) {p : τ₁ → τ} (hp : Function.Injective p) :
    Function.Injective (push k p) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hij := hp (show p i = p j from congrArg Sigma.fst h)
  subst j
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2)

theorem mate_push (k : τ → Order M) (p : τ₁ → τ) (c : Bool) (a : Pts (k ∘ p)) :
    mate k c (push k p a) = push k p (mate (k ∘ p) c a) := rfl

variable (e : τ₁ ⊕ τ₂ ≃ τ) (k : τ → Order M)

abbrev l (e : τ₁ ⊕ τ₂ ≃ τ) := ⇑e ∘ Sum.inl
abbrev r (e : τ₁ ⊕ τ₂ ≃ τ) := ⇑e ∘ Sum.inr

theorem inj_l : Function.Injective (l e) := e.injective.comp Sum.inl_injective
theorem inj_r : Function.Injective (r e) := e.injective.comp Sum.inr_injective

def slots : Pts (k ∘ l e) ⊕ Pts (k ∘ r e) ≃ Pts k :=
  (Equiv.sumSigmaDistrib (fun i => Slot (k (e i)).val)).symm.trans
    (Equiv.sigmaCongrLeft (β := fun i => Slot (k i).val) e)

theorem slot_all (p : Pts k → Prop) :
    (∀ a, p a) ↔ (∀ a, p (push k (l e) a)) ∧ (∀ b, p (push k (r e) b)) :=
  all_iff (slots e k) p

abbrev Maps (k : τ → Order M) := Pts k → Pts k
abbrev MapPair (e : τ₁ ⊕ τ₂ ≃ τ) (k : τ → Order M) := Maps (k ∘ l e) × Maps (k ∘ r e)

def combine (F : MapPair e k) : Maps k :=
  slots e k ∘ Sum.map F.1 F.2 ∘ (slots e k).symm

theorem combine_l (F : MapPair e k) (a : Pts (k ∘ l e)) :
    combine e k F (push k (l e) a) = push k (l e) (F.1 a) := by
  change combine e k F (slots e k (.inl a)) = _
  simp only [combine, Function.comp_apply, Equiv.symm_apply_apply, Sum.map_inl]
  rfl

theorem combine_r (F : MapPair e k) (a : Pts (k ∘ r e)) :
    combine e k F (push k (r e) a) = push k (r e) (F.2 a) := by
  change combine e k F (slots e k (.inr a)) = _
  simp only [combine, Function.comp_apply, Equiv.symm_apply_apply, Sum.map_inr]
  rfl

theorem combine_injective : Function.Injective (combine e k) := by
  intro F G h
  apply Prod.ext
  · funext a
    apply push_inj k (inj_l e)
    rw [← combine_l, h, combine_l]
  · funext a
    apply push_inj k (inj_r e)
    rw [← combine_r, h, combine_r]

def Separate (f : Maps k) : Prop :=
  ∀ a, (e.symm (f a).1).isLeft = (e.symm a.1).isLeft

theorem side_l (a : Pts (k ∘ l e)) :
    (e.symm (push k (l e) a).1).isLeft = true := by simp [push, l]

theorem side_r (a : Pts (k ∘ r e)) :
    (e.symm (push k (r e) a).1).isLeft = false := by simp [push, r]

theorem separate_combine (F : MapPair e k) : Separate e k (combine e k F) := by
  rw [Separate, slot_all e k]
  constructor
  · intro a
    rw [combine_l, side_l, side_l]
  · intro a
    rw [combine_r, side_r, side_r]

theorem mem_range_combine {f : Maps k} (hf : Separate e k f) :
    f ∈ Set.range (combine e k) := by
  have hl (a : Pts (k ∘ l e)) : ∃ b, f (push k (l e) a) = push k (l e) b := by
    have h := hf (push k (l e) a)
    obtain ⟨b | b,hb⟩ := (slots e k).surjective (f (push k (l e) a))
    · exact ⟨b,hb.symm⟩
    · change push k (r e) b = _ at hb
      rw [← hb, side_r, side_l] at h
      contradiction
  have hr (a : Pts (k ∘ r e)) : ∃ b, f (push k (r e) a) = push k (r e) b := by
    have h := hf (push k (r e) a)
    obtain ⟨b | b,hb⟩ := (slots e k).surjective (f (push k (r e) a))
    · change push k (l e) b = _ at hb
      rw [← hb, side_l, side_r] at h
      contradiction
    · exact ⟨b,hb.symm⟩
  choose g hg using hl
  choose u hu using hr
  refine ⟨(g,u), funext ((slot_all e k _).2 ⟨?_, ?_⟩)⟩
  · intro a
    exact (combine_l _ _ _ _).trans (hg a).symm
  · intro a
    exact (combine_r _ _ _ _).trans (hu a).symm

end GraphClustering.Cycle.Diag.Sep
end
