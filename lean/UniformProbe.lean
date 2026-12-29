module

public import UniformProbeBody
public import UniformProbeBudget
public import UniformClip

/-! A uniform program for the probe decision at a single trial. The two
natural counters, attenuation parameter and comparison threshold are
separate inputs from the design calculation. The guarded instructions
remain safe in empty dimensions. -/

@[expose] public section
namespace GraphClustering.UniformProbe

open Probe (E Op Rect)
open TrialSearch (Params steps width accepts)
variable {n p : ℕ}

structure Program (n p : ℕ) where
  clip : UniformClip.Program n
  history : Body n p
  gates : Fin (n+1) → Fin (n+2) → List (NetEval.Expr (Fin n))

def program (n p : ℕ) : Program n p where
  clip := UniformClip.program n
  history := body n p
  gates u w := blocks n u.val w.val

def counter (n i : ℕ) : Fin (n+1) := ⟨min n i,Nat.lt_succ_of_le (min_le_left _ _)⟩

namespace Program

def select (P : Program n p) (u w : ℕ) := P.gates (counter n u) (counter (n+1) w)

noncomputable def scores (P : Program n p) (D r : ℝ) (H : Board n n) (x : Row p)
    (X : Board n p) :=
  (P.history.process (P.clip.eval H r D) x X n).scores

noncomputable def run (P : Program n p) (D r thresh : ℝ) (u w : ℕ)
    (H : Board n n) (x : Row p) (X : Board n p) : Bool :=
  accept (P.select u w) thresh (P.scores D r H x X)

def safe (P : Program n p) (D r : ℝ) (u w : ℕ) (H : Board n n) (x : Row p)
    (X : Board n p) : Prop :=
  P.clip.safe H r D ∧ P.history.safe (P.clip.eval H r D) x X ∧
    ∀ a ∈ P.select u w, a.safe (P.scores D r H x X)

def work (P : Program n p) (u w : ℕ) :=
  P.clip.work + P.history.work + blockWork (P.select u w)

end Program

theorem work_le (n p u w : ℕ) : (program n p).work u w ≤ budget n p :=
  Nat.add_le_add (Nat.add_le_add (UniformClip.work_le_six n) (body_le n p))
    (blockWork_le n (min n u) (min (n+1) w))

theorem safe (H : Op n) (x : E p) (X : Rect n p) (D r : ℝ) (u w : ℕ) :
    (program n p).safe D r u w (entries H) (row x) (entries X) := by
  refine ⟨UniformClip.safe (H := H) r D,?_,block_safe _ _ _⟩
  let A := (UniformClip.program n).eval (entries H) r D
  have he : entries (Replicate.operator (Matrix.of A)) = A :=
    UniformClip.entries_operator (Matrix.of A)
  change (body n p).safe A (row x) (entries X)
  rw [← he]
  exact body_safe _ _ _

theorem run_eq {H : Op n} (hs : Probe.Sym H) (x : E p) (X : Rect n p)
    (t : Params) (r : ℝ) (ht : steps t n r ≤ n) :
    (program n p).run t.D r ((min (n+1) (width r) : ℕ) * t.b^2 * r^2 / 10)
      (min n (steps t n r)) (min (n+1) (width r)) (entries H) (row x) (entries X) = true ↔
    accepts t r H x X := by
  have hc : (UniformClip.program n).eval (entries H) r t.D =
      entries (Probe.clip r t.D H) := UniformClip.eval_eq hs r t.D
  simp only [Program.run,Program.scores,Program.select,program,counter,min_eq_right
    (min_le_left _ _),hc]
  exact accept_capped (value (Probe.clip r t.D H) x X) _
    (scores_eq _ x X) (fun j => (j:ℝ) * t.b^2 * r^2 / 10) _ _ ht

end GraphClustering.UniformProbe
