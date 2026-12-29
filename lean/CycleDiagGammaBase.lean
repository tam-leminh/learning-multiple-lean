module

public import CycleDiag
public import CycleGammaRegroup
public import CycleMultiTwo

/-! Appendix P (66). A marked diagram singles out one pair between
traces 0 and 1 and another between traces 2 and 3. After the disconnected
diagrams cancel, this forces a break on each of the four traces. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset
open scoped Classical

namespace Marked

def partner : Fin 4 → Fin 4 := ![1,0,3,2]
def block : Fin 4 → Bool := ![false,false,true,true]

theorem partner_inv (i : Fin 4) : partner (partner i) = i := by fin_cases i <;> rfl
theorem partner_ne (i : Fin 4) : partner i ≠ i := by fin_cases i <;> decide
theorem block_partner (i : Fin 4) : block (partner i) = block i := by fin_cases i <;> rfl
theorem block_eq_iff (i j : Fin 4) :
    block j = block i ↔ j = i ∨ j = partner i := by fin_cases i <;> fin_cases j <;> decide

variable {M : ℕ} {k : Fin 4 → Order M}

abbrev Pick (k : Fin 4 → Order M) := ∀ i, Slot (k i).val

def pt (x : Pick k) (i : Fin 4) : Pts k := ⟨i, x i⟩

def Joins (f : Pts k → Pts k) (x : Pick k) : Prop :=
  ∀ i, f (pt x i) = pt x (partner i)

def Full (f : Pts k → Pts k) : Prop :=
  Function.Involutive f ∧ ∀ a, (f a).1 ≠ a.1

theorem Full.moved {f : Pts k → Pts k} (hf : Full f) (a : Pts k) : f a ≠ a :=
  fun he => hf.2 a (congrArg Sigma.fst he)

theorem Full.valid {f : Pts k → Pts k} (hf : Full f) : Valid k false f :=
  ⟨hf.1, fun a _ => hf.2 a, fun i => ⟨(0,false), hf.moved _⟩, by simp⟩

/-- At fixed orders and matching, the choices of marked pairs depend
only on the pairing, independently of the matrix indices. -/
def choices (f : Pts k → Pts k) : ℕ := (univ.filter (Joins f)).card

theorem choice_inj (f : Pts k → Pts k) :
    Set.InjOn (fun x : Pick k => (x 0, x 2)) ↑(univ.filter (Joins f)) := by
  intro x hx y hy he
  have h₀ : x 0 = y 0 := congrArg Prod.fst he
  have h₂ : x 2 = y 2 := congrArg Prod.snd he
  have hp (i : Fin 4) (h : x i = y i) : x (partner i) = y (partner i) := by
    have he' : pt x (partner i) = pt y (partner i) := by
      rw [← (mem_filter.mp hx).2 i, ← (mem_filter.mp hy).2 i]
      simp only [pt, h]
    exact eq_of_heq (Sigma.mk.inj he').2
  funext i
  fin_cases i
  · exact h₀
  · exact hp 0 h₀
  · exact h₂
  · exact hp 2 h₂

theorem choices_le (f : Pts k → Pts k) :
    choices f ≤ (2 * (k 0).val) * (2 * (k 2).val) := by
  rw [choices, ← card_image_of_injOn (choice_inj f)]
  exact card_le_univ _ |>.trans_eq (by simp [Slot, mul_comm])

private theorem trace_lands {f : Pts k → Pts k} (hinv : Function.Involutive f)
    {x : Pick k} (hx : Joins f x) (i : Fin 4)
    (hb : ∀ y c, ¬Break k f c ⟨i,y⟩) :
    (∀ y, (f ⟨i,y⟩).1 = partner i) ∧ (∀ z, (f ⟨partner i,z⟩).1 = i) := by
  have hm (a : Pts k) (ha : a.1 = i) (c : Bool) : f (mate k c a) = mate k c (f a) := by
    rcases a with ⟨j,y⟩
    change j = i at ha
    subst j
    exact not_not.mp (hb y c)
  have h₁ (c : Bool) (a : Pts k) (ha : a.1 = i) (h : (f a).1 = partner i) :
      (f (mate k c a)).1 = partner i := by
    rw [hm a ha c]
    exact h
  have h₂ (c : Bool) (a : Pts k) (h : (f a).1 = i) :
      (f (mate k c a)).1 = i := by
    have he := hm (f a) h c
    rw [hinv] at he
    rw [← he, hinv]
    exact h
  constructor
  · refine slot_induction (P := fun y => (f ⟨i,y⟩).1 = partner i) (x := x i) ?_ ?_ ?_
    · exact congrArg Sigma.fst (hx i)
    · exact fun y h => h₁ false ⟨i,y⟩ rfl h
    · exact fun y h => h₁ true ⟨i,y⟩ rfl h
  · refine slot_induction (P := fun y => (f ⟨partner i,y⟩).1 = i) (x := x (partner i)) ?_ ?_ ?_
    · exact (congrArg Sigma.fst (hx (partner i))).trans (partner_inv i)
    · exact fun y h => h₂ false ⟨partner i,y⟩ h
    · exact fun y h => h₂ true ⟨partner i,y⟩ h

theorem residual {f : Pts k → Pts k} (hinv : Function.Involutive f)
    (hcross : ¬Shared block f) {x : Pick k} (hx : Joins f x) : Residual k f := by
  intro i
  by_contra! hb
  have h := trace_lands hinv hx i hb
  have he (a : Pts k) (ha : block a.1 = block i) : block (f a).1 = block i := by
    rcases a with ⟨j,y⟩
    rcases (block_eq_iff i j).mp ha with rfl|rfl
    · rw [h.1]
      exact block_partner _
    · rw [h.2]
  apply hcross
  intro a
  have he' : block (f a).1 = block i ↔ block a.1 = block i :=
    ⟨fun h => by simpa only [hinv a] using he (f a) h, he a⟩
  generalize block (f a).1 = b at he' ⊢
  generalize block a.1 = c at he' ⊢
  generalize block i = d at he'
  cases b <;> cases c <;> cases d <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false,
    iff_false, iff_true, not_true_eq_false]

end Marked

open Marked
variable {M : ℕ}

/-- The two distinguished pairs, with the inverse eigenvalues included.
Fixed points and disconnected diagrams receive weight zero. -/
def gammaWeight (k : Fin 4 → Order M) (f : Pts k → Pts k) : ℝ :=
  if Full f ∧ ¬Shared block f then
    (choices f : ℝ) / ((2 * (k 0).val) * (2 * (k 2).val) : ℕ)
  else 0

theorem gammaWeight_abs_le (k : Fin 4 → Order M) (f : Pts k → Pts k) :
    |gammaWeight k f| ≤ 1 := by
  rw [gammaWeight]
  split
  · have h₀ : 0 < (k 0).val := NeZero.pos _
    have h₂ : 0 < (k 2).val := NeZero.pos _
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact_mod_cast choices_le f
  · simp

end GraphClustering.Cycle.Diag
end
