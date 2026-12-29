module

public import CycleDiagGammaMarks
public import CycleDiagExpansionBase

/-! Reindex the two pairs of traces by a vector of four orders and one
labelling of all slots. The entry colour includes the replicate. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Marked
open Finset Gamma
open scoped Classical

variable {M : ℕ} {k : Fin 4 → Order M} {β : Type*}

private def enumerate (T : Type*) : (T × T) × (T × T) ≃ (Fin 4 → T) where
  toFun t := ![t.1.1, t.1.2, t.2.1, t.2.2]
  invFun v := ((v 0,v 1),(v 2,v 3))
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

def trace (w : Pts k → β) (i : Fin 4) : TraceChoice β M :=
  ⟨k i, fun y => w ⟨i,y⟩⟩

def first (w : Pts k → β) : TracePair β M := (trace w 0, trace w 1)
def second (w : Pts k → β) : TracePair β M := (trace w 2, trace w 3)

private def orders (M : ℕ) (β : Type*) :
    (Fin 4 → TraceChoice β M) ≃ Σ k : Fin 4 → Order M, (Pts k → β) where
  toFun v := ⟨fun i => (v i).1, fun a => (v a.1).2 a.2⟩
  invFun p := trace p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_pairs [Fintype β] (M : ℕ) (F : TracePair β M → TracePair β M → ℝ) :
    (∑ u, ∑ v, F u v) =
      ∑ k : Fin 4 → Order M, ∑ w : Pts k → β, F (first w) (second w) := by
  let e := (enumerate (TraceChoice β M)).trans (orders M β)
  have h := Equiv.sum_comp e.symm (fun p => F p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_sigma] at h
  exact h.symm

variable {ρ I ι κ : Type*}

theorem fits_entry (s : Fin 4 → ρ) (w : Pts k → β) (f : Pts k → Pts k) :
    Fits (Expansion.entry s w) f ↔ Shared s f ∧ ∀ a, w (f a) = w a := by
  constructor
  · exact fun h => ⟨fun a => congrArg Prod.fst (h a), fun a => congrArg Prod.snd (h a)⟩
  · exact fun h a => Prod.ext (h.1 a) (h.2 a)

variable [DecidableEq ρ]

private theorem occ_entry [DecidableEq β] (s : Fin 4 → ρ) (w : Pts k → β)
    (i : Fin 4) (r : ρ) (l : β) :
    occ (Expansion.entry s w) i (r,l) =
      if s i = r then Multi.degree (fun y => w ⟨i,y⟩) univ l else 0 := by
  by_cases h : s i = r
  · simp [occ, Expansion.entry, h, Multi.degree]
  · simp [occ, Expansion.entry, h]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : I → Coordinate ι κ) (s : I → ρ) (i j : I)

theorem occ_table (w : Pts k → ι × κ) :
    occ (Expansion.entry ![s i,s j,s i,s j] w) =
      table (beforeMark M A s i j (first w)) (beforeMark M A s i j (second w)) := by
  funext t l
  rcases l with ⟨r,b⟩
  rw [occ_entry]
  fin_cases t <;> rfl

variable [Fintype ρ]

theorem indexed_sum (M : ℕ) :
    fourTraceSum M A s i j =
      ∑ k : Fin 4 → Order M, ∑ w : Pts k → ι × κ,
        weight (beforeMark M A s i j (first w)) * weight (beforeMark M A s i j (second w)) *
          ∑ f, if Valid k false f ∧ Residual k f ∧ Fits (Expansion.entry ![s i,s j,s i,s j] w) f
               then gammaWeight k f else 0 := by
  rw [fourTraceSum_regroup, sum_pairs]
  refine sum_congr rfl fun k _ => sum_congr rfl fun w _ => ?_
  rw [marks_eq _ _ _ (occ_table A s i j w)]

end GraphClustering.Cycle.Diag.Marked
end
