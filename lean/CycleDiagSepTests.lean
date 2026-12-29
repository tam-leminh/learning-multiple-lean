module

public import CycleDiagSepBase

/-! The diagram tests are local to each trace once its partner slots are
known to lie on the same side of the partition. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Sep

variable {M : ℕ} {τ τ₁ τ₂ : Type} {σ : Type*}

def traceTest (s : τ → σ) (mask : τ → Prop) (k : τ → Order M) (f : Maps k) (i : τ) : Prop :=
  (∀ x, f (f ⟨i,x⟩) = ⟨i,x⟩) ∧
  (∀ x, f ⟨i,x⟩ ≠ ⟨i,x⟩ → (f ⟨i,x⟩).1 ≠ i) ∧
  (∃ x, f ⟨i,x⟩ ≠ ⟨i,x⟩) ∧
  (∀ x, s (f ⟨i,x⟩).1 = s i) ∧
  ((∃ x c, Break k f c ⟨i,x⟩) ↔ mask i)

def Test (s : τ → σ) (mask : τ → Prop) (k : τ → Order M) (f : Maps k) : Prop :=
  Valid k false f ∧ Shared s f ∧ ∀ i, ((∃ x c, Break k f c ⟨i,x⟩) ↔ mask i)

theorem test_iff (s : τ → σ) (mask : τ → Prop) (k : τ → Order M) (f : Maps k) :
    Test s mask k f ↔ ∀ i, traceTest s mask k f i := by
  constructor
  · rintro ⟨hv,hs,hm⟩ i
    exact ⟨fun x => hv.inv ⟨i,x⟩, fun x => hv.cross ⟨i,x⟩, hv.noise i,
      fun x => hs ⟨i,x⟩, hm i⟩
  · intro h
    exact ⟨⟨fun a => (h a.1).1 a.2, fun a => (h a.1).2.1 a.2,
      fun i => (h i).2.2.1, fun h => False.elim (Bool.false_ne_true h)⟩,
      fun a => (h a.1).2.2.2.1 a.2, fun i => (h i).2.2.2.2⟩

variable {k : τ → Order M} {p : τ₁ → τ} {f : Maps k} {g : Maps (k ∘ p)}

theorem fixed_push (hp : Function.Injective p)
    (hf : ∀ a, f (push k p a) = push k p (g a)) (a : Pts (k ∘ p)) :
    f (push k p a) = push k p a ↔ g a = a := by
  rw [hf, (push_inj k hp).eq_iff]

theorem break_push (hp : Function.Injective p)
    (hf : ∀ a, f (push k p a) = push k p (g a)) (a : Pts (k ∘ p)) (c : Bool) :
    Break k f c (push k p a) ↔ Break (k ∘ p) g c a := by
  simp only [Break, mate_push, hf, ne_eq, (push_inj k hp).eq_iff]

theorem traceTest_push (s : τ → σ) (mask : τ → Prop) (hp : Function.Injective p)
    (hf : ∀ a, f (push k p a) = push k p (g a)) (i : τ₁) :
    traceTest s mask k f (p i) ↔ traceTest (s ∘ p) (mask ∘ p) (k ∘ p) g i := by
  have hpoint (x : Slot ((k ∘ p) i).val) :
      (⟨p i,x⟩ : Pts k) = push k p ⟨i,x⟩ := rfl
  have hfst (a : Pts (k ∘ p)) : (push k p a).1 = p a.1 := rfl
  simp only [traceTest, hpoint, break_push hp hf, hf, hfst, (push_inj k hp).eq_iff,
    hp.eq_iff, ne_eq, Function.comp_apply]

theorem test_combine (e : τ₁ ⊕ τ₂ ≃ τ) (s : τ → σ) (mask : τ → Prop)
    (k : τ → Order M) (F : MapPair e k) :
    Test s mask k (combine e k F) ↔
      Test (s ∘ l e) (mask ∘ l e) (k ∘ l e) F.1 ∧
      Test (s ∘ r e) (mask ∘ r e) (k ∘ r e) F.2 := by
  rw [test_iff, all_iff e, test_iff, test_iff]
  exact and_congr (forall_congr' (traceTest_push s mask (inj_l e) (combine_l e k F)))
    (forall_congr' (traceTest_push s mask (inj_r e) (combine_r e k F)))

end GraphClustering.Cycle.Diag.Sep
end
