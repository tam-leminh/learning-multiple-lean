module

public import LocalMatrix

/-! Counting embeddings through a specified endpoint by recording, for
each successive step, a neighbor index in a bounded-degree row. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Finset GraphClustering.Degree
open scoped Classical

namespace GraphClustering.LocalLaw

variable {n j D : ℕ}

private theorem neighbor_count (g : Graph n) (v : Fin n) :
    Fintype.card {u : Fin n // g (sortEdge v u) = true} ≤ degree g v := by
  let I := {e : Edge n // (e.1 = v ∨ e.2 = v) ∧ g e = true}
  let encode : {u : Fin n // g (sortEdge v u) = true} → I :=
    fun u => ⟨sortEdge v u, by
      refine ⟨?_, u.property⟩
      rcases le_total v u.val with h | h
      · exact Or.inl (min_eq_left h)
      · exact Or.inr (max_eq_left h)⟩
  have hi : Function.Injective encode := by
    intro u w h
    have he : sortEdge v u = sortEdge v w := congrArg Subtype.val h
    apply Subtype.ext
    have hm := congrArg Prod.fst he
    have hx := congrArg Prod.snd he
    simp only [sortEdge, min_def, max_def] at hm hx
    split_ifs at hm hx <;> omega
  apply (Fintype.card_le_of_injective encode hi).trans_eq
  unfold I degree
  rw [Fintype.card_subtype, sum_boole, Nat.cast_id]

private theorem ranks (g : Graph n) (hD : 0 < D) :
    ∃ rank : Fin n → Fin n → Fin D, ∀ v u w, degree g v ≤ D →
      g (sortEdge v u) = true → g (sortEdge v w) = true → rank v u = rank v w → u = w := by
  have h (v : Fin n) (hv : degree g v ≤ D) :
      Nonempty ({u : Fin n // g (sortEdge v u) = true} ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact (neighbor_count g v).trans hv)
  let enc (v : Fin n) (hv : degree g v ≤ D) := Classical.choice (h v hv)
  refine ⟨fun v u => if hv : degree g v ≤ D then
      if hu : g (sortEdge v u) = true then enc v hv ⟨u,hu⟩ else ⟨0,hD⟩
    else ⟨0,hD⟩, ?_⟩
  intro v u w hv hu hw he
  simp only [dite_eq_left hv, dite_eq_left hu, dite_eq_left hw] at he
  exact congrArg Subtype.val ((enc v hv).injective he)

def atomDegree (a : Atom) : ℕ := 1 + ∑ i, (degreeIn (line a.1) i + a.2 i)

def orient (rev : Bool) (i : Fin (j+1)) : Fin (j+1) := if rev then i.rev else i

private theorem step_present {a : Atom} {g : Graph n} {f : Place a n}
    (hf : occurs (line a.1) a.2 f g) (rev : Bool) (i : Fin a.1) :
    g (sortEdge (f (orient rev i.castSucc)) (f (orient rev i.succ))) = true := by
  have h (k : Fin a.1) : g (sortEdge (f k.castSucc) (f k.succ)) = true := by
    apply hf.1
    exact mem_image.mpr ⟨(k.castSucc,k.succ),mem_image.mpr ⟨k,mem_univ _,rfl⟩,rfl⟩
  cases rev with
  | false => exact h i
  | true =>
    simp only [orient, ↓reduceIte, Fin.rev_castSucc, Fin.rev_succ]
    simpa only [sortEdge, min_comm, max_comm] using h i.rev

def active (a : Atom) (g : Graph n) (rev : Bool) (v : Fin n) (f : Place a n) : Prop :=
  occurs (line a.1) a.2 f g ∧ f (orient rev 0) = v

/-- A path of either orientation has at most D choices at each step,
including when repeated visits are prohibited. -/
theorem active_count (a : Atom) (g : Graph n) (rev : Bool) (v : Fin n) :
    Fintype.card {f // active a g rev v f} ≤ (atomDegree a)^a.1 := by
  obtain ⟨rank,hr⟩ := ranks g (show 0 < atomDegree a by unfold atomDegree; omega)
  let code (f : {f // active a g rev v f}) (i : Fin a.1) :=
    rank (f.val (orient rev i.castSucc)) (f.val (orient rev i.succ))
  have hcode : Function.Injective code := by
    intro f u he
    have hall (i : Fin (a.1+1)) : f.val (orient rev i) = u.val (orient rev i) := by
      induction i using Fin.induction with
      | zero => exact f.property.2.trans u.property.2.symm
      | succ i ih =>
        have he' := congrFun he i
        unfold code at he'
        rw [← ih] at he'
        have hu := step_present u.property.1 rev i
        rw [← ih] at hu
        apply hr _ _ _ _ (step_present f.property.1 rev i) hu he'
        rw [f.property.1.2, atomDegree]
        exact (single_le_sum (f := fun i => degreeIn (line a.1) i + a.2 i)
          (fun _ _ => Nat.zero_le _) (mem_univ _)).trans (Nat.le_add_left _ _)
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    cases rev with
    | false => exact hall i
    | true => simpa [orient] using hall i.rev
  exact (Fintype.card_le_of_injective code hcode).trans_eq
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])

end GraphClustering.LocalLaw
end
