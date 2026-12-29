module

public import CycleMultiGroup

/-! Labelled Wick diagrams for Appendix P. Fixed points are mean positions.
An unbroken factor is either internal to a mean run or belongs to a
two-factor noise loop. -/

@[expose] public section
open Finset
namespace GraphClustering.Cycle.Diag
noncomputable section

abbrev Order (M : ℕ) := ↥(Icc 3 M)
variable {M : ℕ} {τ : Type*}

instance (k : Order M) : NeZero k.val :=
  ⟨(lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp k.property).1).ne'⟩

abbrev Pts (k : τ → Order M) := Σ i, Slot (k i).val

def mate (k : τ → Order M) (c : Bool) (a : Pts k) : Pts k :=
  ⟨a.1, if c then colMate a.2 else rowMate a.2⟩

structure Valid (k : τ → Order M) (mix : Bool) (f : Pts k → Pts k) : Prop where
  inv : Function.Involutive f
  cross : ∀ a, f a ≠ a → (f a).1 ≠ a.1
  noise : ∀ i, ∃ x, f ⟨i,x⟩ ≠ ⟨i,x⟩
  mean : mix = true → ∀ i, ∃ x, f ⟨i,x⟩ = ⟨i,x⟩

def Break (k : τ → Order M) (f : Pts k → Pts k) (c : Bool) (a : Pts k) : Prop :=
  f (mate k c a) ≠ mate k c (f a)

def Residual (k : τ → Order M) (f : Pts k → Pts k) : Prop :=
  ∀ i, ∃ x c, Break k f c ⟨i,x⟩

variable [Fintype τ] [DecidableEq τ]

open scoped Classical in
def ends (k : τ → Order M) (f : Pts k → Pts k) (isMean : Bool) : ℕ :=
  (univ.filter fun u : Bool × Pts k => Break k f u.1 u.2 ∧
    (f u.2 = u.2 ↔ isMean = true)).card

abbrev P (k : τ → Order M) (f : Pts k → Pts k) := ends k f false / 4
abbrev R (k : τ → Order M) (f : Pts k → Pts k) := ends k f true / 2

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def raw (A : τ → Coordinate ι κ) (k : τ → Order M) (f : Pts k → Pts k) : ℝ :=
  ∑ w : Pts k → ι × κ, if ∀ a, w (f a) = w a then
    ∏ i, slotWeight (A i).H (fun x => w ⟨i,x⟩) *
      (∏ x : Slot (k i).val, if f ⟨i,x⟩ = ⟨i,x⟩ then
        (A i).offset (w ⟨i,x⟩).1 (w ⟨i,x⟩).2 else 1) /
          cycleScale ι κ ^ (k i).val
    else 0

def term (A : τ → Coordinate ι κ) (k : τ → Order M) (f : Pts k → Pts k) : ℝ :=
  (∏ i, (A i).c (k i).val / (2 * ((k i).val : ℝ))) * raw A k f

variable {σ : Type*}

def Shared (s : τ → σ) {k : τ → Order M} (f : Pts k → Pts k) : Prop :=
  ∀ a, s (f a).1 = s a.1

open scoped Classical in
def total (M : ℕ) (mix : Bool) (A : τ → Coordinate ι κ) (s : τ → σ)
    (test : ∀ k : τ → Order M, (Pts k → Pts k) → Prop) : ℝ :=
  ∑ k : τ → Order M, ∑ f : Pts k → Pts k,
    if Valid k mix f ∧ Shared s f ∧ test k f then term A k f else 0

end
end GraphClustering.Cycle.Diag
