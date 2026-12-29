module

public import CycleDiagNetBase
public import CycleDiagComponentsBase

/-! An assignment to the vertices of all chains induces labels on both
slots of each factor. This parametrizes the full set of interior
equalities, leaving only the closure equalities on loops. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Pieces

variable {α ι : Type*} {m f : α → α} (P : Pieces m f)

abbrev Labels (ι : Type*) := (c : P.C) → Fin (P.len c + 2) → ι

def place (y : P.Labels ι) (a : α) : ι :=
  let s := P.slots.symm a
  y s.1 (if s.2.2 then s.2.1.succ else s.2.1.castSucc)

theorem place_in (y : P.Labels ι) (c : P.C) (i : Fin (P.len c+1)) :
    P.place y (P.slots ⟨c,i,false⟩) = y c i.castSucc := by
  unfold place
  rw [Equiv.symm_apply_apply]
  rfl

theorem place_out (y : P.Labels ι) (c : P.C) (i : Fin (P.len c+1)) :
    P.place y (P.slots ⟨c,i,true⟩) = y c i.succ := by
  unfold place
  rw [Equiv.symm_apply_apply]
  rfl

def readLabels (x : α → ι) : P.Labels ι :=
  fun c => Fin.cases (x (P.slots ⟨c,0,false⟩)) (fun i => x (P.slots ⟨c,i,true⟩))

theorem read_place (y : P.Labels ι) : P.readLabels (P.place y) = y := by
  funext c i
  cases i using Fin.cases with
  | zero => simp [readLabels,place_in]
  | succ i => simp [readLabels,place_out]

theorem place_injective : Function.Injective (P.place (ι := ι)) :=
  Function.LeftInverse.injective (P.read_place (ι := ι))

theorem place_read (x : α → ι) (hx : ∀ a, x (f a) = x a) :
    P.place (P.readLabels x) = x := by
  funext a
  obtain ⟨⟨c,i,_|_⟩,rfl⟩ := P.slots.surjective a
  · rw [place_in]
    cases i using Fin.cases with
    | zero => simp [readLabels]
    | succ i =>
      have hi := hx (P.slots ⟨c,i.castSucc,true⟩)
      rw [P.step] at hi
      simpa only [readLabels,Fin.castSucc_succ,Fin.cases_succ] using hi.symm
  · simp [place_out,readLabels]

theorem slot_orientation_ne (c : P.C) (i j : Fin (P.len c+1)) :
    P.slots ⟨c,i,true⟩ ≠ P.slots ⟨c,j,false⟩ := by
  intro h
  have hb : true = false := congrArg (fun a => a.2.2) (P.slots.injective h)
  contradiction

/-- After identifying the interior vertices of each chain, the only
remaining constraints are the two terminal labels of each loop. -/
theorem place_iff (hf : Function.Involutive f) (y : P.Labels ι) :
    (∀ a, P.place y (f a) = P.place y a) ↔
      ∀ c, P.loop c = true → y c 0 = y c (Fin.last (P.len c+1)) := by
  constructor
  · intro h c hc
    have he := h (P.slots ⟨c,Fin.last (P.len c),true⟩)
    simpa only [P.wrap c hc,place_in,place_out,Fin.castSucc_zero,Fin.succ_last] using he
  intro h
  have hs (c : P.C) (i : Fin (P.len c)) :
      P.place y (P.slots ⟨c,i.succ,false⟩) = P.place y (P.slots ⟨c,i.castSucc,true⟩) := by
    rw [place_in,place_out,Fin.castSucc_succ]
  have hw (c : P.C) (hc : P.loop c = true) :
      P.place y (P.slots ⟨c,0,false⟩) =
        P.place y (P.slots ⟨c,Fin.last (P.len c),true⟩) := by
    rw [place_in,place_out,Fin.castSucc_zero,Fin.succ_last]
    exact h c hc
  intro a
  obtain ⟨⟨c,i,_|_⟩,rfl⟩ := P.slots.surjective a
  · cases i using Fin.cases with
    | zero =>
      cases hc : P.loop c with
      | false => rw [P.first c hc]
      | true =>
        rw [show f (P.slots ⟨c,0,false⟩) = P.slots ⟨c,Fin.last (P.len c),true⟩ from
          (congrArg f (P.wrap c hc)).symm.trans (hf _)]
        exact (hw c hc).symm
    | succ i =>
      rw [show f (P.slots ⟨c,i.succ,false⟩) = P.slots ⟨c,i.castSucc,true⟩ from
        (congrArg f (P.step c i)).symm.trans (hf _)]
      exact (hs c i).symm
  · cases i using Fin.lastCases with
    | last =>
      cases hc : P.loop c with
      | false => rw [P.last c hc]
      | true => rw [P.wrap c hc]; exact hw c hc
    | cast i =>
      rw [P.step]
      exact hs c i

end GraphClustering.Cycle.Diag.Pieces
end

