module

public import CycleFixedShiftBase
public import CycleLoopBase
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
Appendix P. Counting nonzero pairs of slot assignments with specified
partial matches. A row pair with a known endpoint costs at most D choices,
and a column pair with a known endpoint is completely determined.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle

open Finset

variable {n p k l D N : ℕ} [NeZero k] [NeZero l]

/-- Each position starts one block, a row pair or a shared column. -/
private def nextSlot (x : Slot k) : Slot k :=
  if x.2 then (x.1 + 1, false) else (x.1, true)

private def freeBlocks (s : Finset (Slot k)) : Finset (Slot k) :=
  univ.filter fun x => x ∉ s ∧ nextSlot x ∉ s

open scoped Fin.NatCast in
private lemma nextSlot_all {P : Slot k → Prop} {x : Slot k}
    (hx : P x) (hs : ∀ i, P i → P (nextSlot i)) : ∀ i, P i := by
  obtain ⟨a, ha⟩ : ∃ a, P (a, false) := by
    rcases x with ⟨a,_|_⟩
    · exact ⟨a, hx⟩
    · exact ⟨a + 1, hs _ hx⟩
  have hstep (j : ℕ) : P (a + j, false) := by
    induction j with
    | zero => simpa only [Nat.cast_zero, add_zero] using ha
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact hs _ (hs _ ih)
  have hall (i : Fin k) : P (i, false) := by
    simpa only [Fin.cast_val_eq_self, add_sub_cancel] using hstep (i - a).val
  rintro ⟨i,_|_⟩
  · exact hall i
  · exact hs _ (hall i)

/-- A nonempty proper subset has an incoming boundary edge in the cyclic
order. Its predecessor is unmatched but does not start a free block. -/
private lemma freeBlocks_lt {s : Finset (Slot k)} (hs : s.Nonempty) (hp : s.card < 2*k) :
    (freeBlocks s).card < 2*k - s.card := by
  have hslot : (univ : Finset (Slot k)).card = 2*k := by simp [Slot, Nat.mul_comm]
  have hc : (univ \ s).card = 2*k - s.card := by rw [card_sdiff_of_subset (subset_univ _), hslot]
  have hsub : freeBlocks s ⊆ univ \ s :=
    fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
  rw [← hc]
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
  intro heq
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ \ s).card by omega)
  obtain ⟨y,hy⟩ := hs
  refine nextSlot_all (P := fun i => i ∉ s) (mem_sdiff.mp hx).2 ?_ y hy
  intro i hi
  have hi' : i ∈ freeBlocks s := heq.symm ▸ mem_sdiff.mpr ⟨mem_univ i, hi⟩
  exact (mem_filter.mp hi').2.2

private abbrev Assignment (n p k : ℕ) := Slot k → Fin n × Fin p

variable {H : Matrix (Fin n) (Fin n) ℝ}

private lemma row_code (hD : ∀ i, (univ.filter fun j => H i j ≠ 0).card ≤ D)
    (hd : 1 ≤ D) :
    ∃ r : Fin n → Fin n → Fin D, ∀ i j j', H i j ≠ 0 → H i j' ≠ 0 → r i j = r i j' → j = j' := by
  let s (i : Fin n) := univ.filter fun j => H i j ≠ 0
  have he (i : Fin n) : Nonempty (↥(s i) ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin]; exact hD i)
  let code (i : Fin n) := Classical.choice (he i)
  refine ⟨fun i j => if h : j ∈ s i then code i ⟨j,h⟩ else ⟨0,hd⟩, ?_⟩
  intro i j j' hj hj'
  have h₁ : j ∈ s i := mem_filter.mpr ⟨mem_univ _, hj⟩
  have h₂ : j' ∈ s i := mem_filter.mpr ⟨mem_univ _, hj'⟩
  simp only [h₁, h₂, dite_true]
  exact fun h => congrArg Subtype.val ((code i).injective h)

private lemma row_support (hH : H.IsSymm) {w : Assignment n p k} (hw : slotWeight H w ≠ 0)
    (i : Fin k) (b : Bool) : H (w (i,b)).1 (w (i,!b)).1 ≠ 0 := by
  have h := (mul_ne_zero_iff.mp ((prod_ne_zero_iff.mp hw) i (mem_univ i))).1
  cases b with
  | false => exact h
  | true => rw [← hH.apply]; exact h

private lemma col_eq {w : Assignment n p k} (hw : slotWeight H w ≠ 0) (i : Fin k) :
    (w (i,true)).2 = (w (i+1,false)).2 := by
  have h := (mul_ne_zero_iff.mp ((prod_ne_zero_iff.mp hw) i (mem_univ i))).2
  by_contra hn
  exact h (ite_eq_right hn)

/-- Each free row block stores its first endpoint, and each free column
block stores its common column. The remaining coordinates are constrained. -/
private def baseCode (hn : n ≤ N) (hp : p ≤ N) (s : Finset (Slot k)) (w : Assignment n p k)
    (x : ↥(freeBlocks s)) : Fin N :=
  if x.val.2 then Fin.castLE hp (w x.val).2 else Fin.castLE hn (w x.val).1

private lemma col_recovery {s : Finset (Slot k)} (hn : n ≤ N) (hp : p ≤ N)
    {w w' : Assignment n p k} (hw : slotWeight H w ≠ 0) (hw' : slotWeight H w' ≠ 0)
    (hfix : ∀ x ∈ s, w x = w' x) (hbase : baseCode hn hp s w = baseCode hn hp s w')
    (i : Fin k) : (w (i,true)).2 = (w' (i,true)).2 := by
  by_cases hl : (i,true) ∈ s
  · rw [hfix _ hl]
  by_cases hr : (i+1,false) ∈ s
  · rw [col_eq hw, col_eq hw', hfix _ hr]
  have hf : (i,true) ∈ freeBlocks s := mem_filter.mpr ⟨mem_univ _,hl,hr⟩
  exact Fin.castLE_injective hp (congrFun hbase ⟨(i,true),hf⟩)

/-- If the right endpoint is fixed, read this row backwards. Both
orientations have at most D nonzero choices by symmetry. -/
private def anchor (s : Finset (Slot k)) (i : Fin k) : Bool := decide ((i,true) ∈ s)

private lemma row_recovery {s : Finset (Slot k)} (hn : n ≤ N) (hp : p ≤ N)
    {w w' : Assignment n p k} (hfix : ∀ x ∈ s, w x = w' x)
    (hbase : baseCode hn hp s w = baseCode hn hp s w') (i : Fin k) :
    (w (i,anchor s i)).1 = (w' (i,anchor s i)).1 := by
  by_cases hr : (i,true) ∈ s
  · simp only [anchor, hr, decide_true, hfix _ hr]
  simp only [anchor, hr, decide_false]
  by_cases hl : (i,false) ∈ s
  · rw [hfix _ hl]
  have hf : (i,false) ∈ freeBlocks s := mem_filter.mpr ⟨mem_univ _,hl,hr⟩
  exact Fin.castLE_injective hn (congrFun hbase ⟨(i,false),hf⟩)

/-- Fixing matched positions leaves one sparse row choice per index
and one unconstrained label per untouched block. -/
private lemma assignments_bound (hH : H.IsSymm)
    (hD : ∀ i, (univ.filter fun j => H i j ≠ 0).card ≤ D)
    (hd : 1 ≤ D) (hn : n ≤ N) (hp : p ≤ N) (s : Finset (Slot k))
    (A : Finset (Assignment n p k)) (hA : ∀ w ∈ A, slotWeight H w ≠ 0)
    (hfix : ∀ w ∈ A, ∀ w' ∈ A, ∀ x ∈ s, w x = w' x) :
    A.card ≤ D^k * N^(freeBlocks s).card := by
  obtain ⟨r,hr⟩ := row_code hD hd
  let code (w : Assignment n p k) : (Fin k → Fin D) × (↥(freeBlocks s) → Fin N) :=
    (fun i => r (w (i,anchor s i)).1 (w (i,!(anchor s i))).1, baseCode hn hp s w)
  have hinj : Set.InjOn code A := by
    intro w hw w' hw' he
    have hbase : baseCode hn hp s w = baseCode hn hp s w' := congrArg Prod.snd he
    have hcol := col_recovery hn hp (hA w hw) (hA w' hw') (hfix w hw w' hw') hbase
    have hrow (i : Fin k) (b : Bool) : (w (i,b)).1 = (w' (i,b)).1 := by
      have hfst := row_recovery hn hp (hfix w hw w' hw') hbase i
      have hrank : r (w (i,anchor s i)).1 (w (i,!(anchor s i))).1 =
          r (w' (i,anchor s i)).1 (w' (i,!(anchor s i))).1 :=
        congrFun (congrArg Prod.fst he) i
      rw [hfst] at hrank
      have hsup := row_support hH (hA w hw) i (anchor s i)
      rw [hfst] at hsup
      have hsnd := hr _ _ _ hsup (row_support hH (hA w' hw') i (anchor s i)) hrank
      have hb : b = anchor s i ∨ b = !(anchor s i) := by cases b <;> cases anchor s i <;> decide
      rcases hb with rfl | rfl
      · exact hfst
      · exact hsnd
    funext x
    refine Prod.ext (hrow x.1 x.2) ?_
    rcases x with ⟨i,_|_⟩
    · have hc := hcol (i-1)
      rw [col_eq (hA w hw), col_eq (hA w' hw'), sub_add_cancel] at hc
      exact hc
    · exact hcol i
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    using card_le_card_of_injOn (t := univ) code (fun _ _ => mem_univ _) hinj

private lemma projection_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset (α × β)) {L R : ℕ} (hR : (A.image Prod.snd).card ≤ R)
    (hL : ∀ v, ((A.filter fun a => a.2 = v).image Prod.fst).card ≤ L) :
    A.card ≤ L*R := by
  have hf (v : β) : (A.filter fun a => a.2 = v).card ≤ L := by
    have hi : Set.InjOn Prod.fst (↑(A.filter fun a => a.2 = v) : Set (α × β)) := by
      intro x hx y hy he
      exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rw [← card_image_of_injOn hi]
    exact hL v
  rw [card_eq_sum_card_fiberwise (s := A) (f := fun t : α × β => t.2) (t := A.image Prod.snd)
    (fun _ h => mem_image_of_mem _ h)]
  apply le_trans (sum_le_sum (fun v _ => hf v))
  rw [sum_const, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left L hR

private lemma count_left (hH : H.IsSymm)
    (hD : ∀ i, (univ.filter fun j => H i j ≠ 0).card ≤ D)
    (hd : 1 ≤ D) (hn : n ≤ N) (hp : p ≤ N) (hN : 0 < N)
    (s : Finset (Slot k)) (hs : s.Nonempty) (hs' : s.card < 2*k)
    (A : Finset (Assignment n p k × Assignment n p l))
    (ha : ∀ a ∈ A, slotWeight H a.1 ≠ 0 ∧ slotWeight H a.2 ≠ 0)
    (hfix : ∀ a ∈ A, ∀ b ∈ A, a.2 = b.2 → ∀ i ∈ s, a.1 i = b.1 i) :
    A.card ≤ D^(k+l) * N^(2*(k+l)-s.card-1) := by
  have hr : (A.image Prod.snd).card ≤ D^l * N^(2*l) := by
    have he : (freeBlocks (∅ : Finset (Slot l))).card = 2*l := by
      simp [freeBlocks, Slot, Nat.mul_comm]
    rw [← he]
    apply assignments_bound hH hD hd hn hp
    · intro w hw
      obtain ⟨a,ham,rfl⟩ := mem_image.mp hw
      exact (ha _ ham).2
    · simp
  have hl (v : Assignment n p l) :
      ((A.filter fun a => a.2 = v).image Prod.fst).card ≤ D^k * N^(freeBlocks s).card := by
    apply assignments_bound hH hD hd hn hp
    · intro w hw
      obtain ⟨a,ham,rfl⟩ := mem_image.mp hw
      exact (ha _ (mem_filter.mp ham).1).1
    · intro w hw w' hw'
      obtain ⟨a,ham,rfl⟩ := mem_image.mp hw
      obtain ⟨b,hbm,rfl⟩ := mem_image.mp hw'
      obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ham
      obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hbm
      exact hfix a ha₁ b hb₁ (ha₂.trans hb₂.symm)
  apply le_trans (projection_bound A hr hl)
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  have := freeBlocks_lt hs hs'
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by omega))

/-- For an injective nonempty partial matching, first choose the assignment
on the opposite side from a proper matched set. In the other assignment,
each match removes one free row or column label and the boundary of the
matched set removes at least one more. -/
theorem partial_pair_count [NeZero n] [NeZero p] (hH : H.IsSymm)
    (hD : ∀ i, (univ.filter fun j => H i j ≠ 0).card ≤ D)
    (hd : 1 ≤ D) (hn : n ≤ N) (hp : p ≤ N) (s : Finset (Slot k)) (f : Slot k → Slot l)
    (hs : partialMatch s f) :
    (univ.filter (fun a : (Slot k → Fin n × Fin p) × (Slot l → Fin n × Fin p) =>
      slotWeight H a.1 ≠ 0 ∧ slotWeight H a.2 ≠ 0 ∧ ∀ i ∈ s, a.1 i = a.2 (f i))).card ≤
      D^(k+l) * N^(2*(k+l)-s.card-1) := by
  let A := univ.filter (fun a : Assignment n p k × Assignment n p l =>
    slotWeight H a.1 ≠ 0 ∧ slotWeight H a.2 ≠ 0 ∧ ∀ i ∈ s, a.1 i = a.2 (f i))
  change A.card ≤ _
  have hA (a) (ha : a ∈ A) : slotWeight H a.1 ≠ 0 ∧ slotWeight H a.2 ≠ 0 ∧
      ∀ i ∈ s, a.1 i = a.2 (f i) := (mem_filter.mp ha).2
  obtain ⟨hs,hf,hk|hl⟩ := hs
  · apply count_left hH hD hd hn hp ((NeZero.pos n).trans_le hn) s hs hk
    · exact fun a ha => ⟨(hA _ ha).1, (hA _ ha).2.1⟩
    · intro a ha b hb he i hi
      rw [(hA a ha).2.2 i hi, (hA b hb).2.2 i hi, he]
  · have hc := card_image_of_injOn hf
    have hl' : (s.image f).card < 2*l := hc.trans_lt hl
    rw [← card_image_of_injective A Prod.swap_injective, add_comm k l, ← hc]
    apply count_left hH hD hd hn hp ((NeZero.pos p).trans_le hp)
      (s.image f) (image_nonempty.mpr hs) hl'
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact ⟨(hA b hb).2.1, (hA b hb).1⟩
    · intro a ha b hb he j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      change x.1 = y.1 at he
      change x.2 (f i) = y.2 (f i)
      rw [← (hA x hx).2.2 i hi, ← (hA y hy).2.2 i hi, he]

end GraphClustering.Cycle
end
