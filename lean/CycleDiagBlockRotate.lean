module

public import CycleDiagEncodeBase
public import CycleDiagSplitBase

/-! Appendix P, Steps 2 and 3. A fixed direction around a trace visits
the row mates and column mates alternately. A cut before a slot is the
same break as the cut after the preceding slot. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

variable {m : ℕ} [NeZero m]

def advance (x : Slot m) : ℕ → Slot m
  | 0 => x
  | t+1 => let y := advance x t
           if y.2 then colMate y else rowMate y

open scoped Fin.NatCast in
theorem advance_even (x : Slot m) (t : ℕ) :
    advance x (2*t) = (x.1+t, x.2) := by
  induction t with
  | zero => simp [advance]
  | succ t ih =>
    rw [Nat.mul_succ, advance, advance, ih]
    cases x.2 <;> simp [colMate, rowMate, add_assoc]

theorem advance_cycle (x : Slot m) : advance x (2*m) = x := by
  rw [advance_even]
  simp

open scoped Fin.NatCast in
theorem advance_cover (x y : Slot m) : ∃ t < 2*m, advance x t = y := by
  rcases x with ⟨a, _|_⟩ <;> rcases y with ⟨b, _|_⟩
  · exact ⟨2 * (b-a).val, by omega, by simp [advance_even]⟩
  · exact ⟨2 * (b-a).val + 1, by omega, by rw [advance, advance_even]; simp [rowMate]⟩
  · exact ⟨2 * (b-1-a).val + 1, by omega,
      by rw [advance, advance_even]; simp [colMate]⟩
  · exact ⟨2 * (b-a).val, by omega, by simp [advance_even]⟩

namespace Cut

variable {τ : Type*} {M : ℕ} {k : τ → Order M} {mix : Bool}
    {f : Pts k → Pts k}

/-- Direction false follows the positive order. Direction true reads backwards. -/
def color (d : Bool) (a : Pts k) : Bool := if d then !a.2.2 else a.2.2

def turn (d : Bool) (a : Pts k) : Pts k := mate k (color d a) a

def broken (f : Pts k → Pts k) (d : Bool) (a : Pts k) : Prop :=
  Break k f (color d a) a

theorem turn_bit (d : Bool) (a : Pts k) : (turn d a).2.2 = !a.2.2 :=
  mate_bit k _ _

theorem turn_color (d : Bool) (a : Pts k) :
    color (!d) (turn d a) = color d a := by
  simp only [color, turn_bit]
  cases d <;> simp

theorem turn_inv (d : Bool) (a : Pts k) : turn (!d) (turn d a) = a := by
  unfold turn
  rw [show color (!d) (mate k (color d a) a) = color d a from turn_color d a]
  exact mate_inv _ _ _

theorem broken_turn (f : Pts k → Pts k) (d : Bool) (a : Pts k) :
    broken f (!d) (turn d a) ↔ broken f d a := by
  unfold broken Break
  rw [turn_color]
  let c := color d a
  change f (mate k c (mate k c a)) ≠ mate k c (f (mate k c a)) ↔
    f (mate k c a) ≠ mate k c (f a)
  rw [mate_inv k c]
  exact not_congr ⟨fun h => (mate_inv k c).eq_iff.mp h.symm,
    fun h => ((mate_inv k c).eq_iff.mpr h).symm⟩

theorem broken_map (hv : Valid k mix f) {a : Pts k} {d e : Bool}
    (hc : color d a = color e (f a)) :
    broken f e (f a) ↔ broken f d a := by
  unfold broken Break
  rw [← hc, hv.inv a]
  exact not_congr ⟨fun h => (hv.inv.eq_iff.mp h).symm,
    fun h => hv.inv.eq_iff.mpr h.symm⟩

theorem advance_step (x : Origins k) (i : τ) (t : ℕ) :
    turn false (k := k) ⟨i,advance (x i) t⟩ = ⟨i,advance (x i) (t+1)⟩ := by
  rw [advance]
  rfl

/-- At least one cut can be chosen as the origin on every residual trace. -/
theorem origin (hr : Residual k f) (i : τ) :
    ∃ x, broken f true ⟨i,x⟩ := by
  obtain ⟨x,c,h⟩ := hr i
  by_cases he : c = x.2
  · have hb : broken f false ⟨i,x⟩ := by simpa [broken, color, he] using h
    exact ⟨(turn false (k := k) ⟨i,x⟩).2, (broken_turn f false _).mpr hb⟩
  · have hc : c = !x.2 := by cases c <;> cases hx : x.2 <;> simp_all
    exact ⟨x, by simpa [broken, color, hc] using h⟩

end Cut
end GraphClustering.Cycle.Diag
end
