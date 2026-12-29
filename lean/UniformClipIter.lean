module

public import UniformClipBase

/-! Correctness of the update schedule for every matrix dimension.
Reversing the list of indices places the column updates in increasing
order under the right-to-left evaluation convention. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformClip

open Probe
variable {n : ℕ} {H : Op n} {r D : ℝ}

structure Schedule (n : ℕ) where
  start : Code n
  step : Fin n → Code n
  finish : Code n

namespace Schedule
variable {s : Schedule n}

def steps (s : Schedule n) (l : List (Fin n)) : List (Code n) :=
  l.map s.step ++ [s.start]

def assemble (s : Schedule n) : Program n :=
  ⟨s.finish :: s.steps (List.finRange n).reverse⟩

theorem assemble_bound {b : ℕ} (hs : charge s.start ≤ b)
    (ht : ∀ i, charge (s.step i) ≤ b) (hf : charge s.finish ≤ b) :
    s.assemble.work ≤ n*n + (n+2)*b := by
  have h : ∀ m ∈ s.assemble.stages, charge m ≤ b := by
    intro m hm
    simp only [assemble,steps,List.mem_cons,List.mem_append,List.mem_map,
      List.not_mem_nil,or_false] at hm
    rcases hm with rfl | ⟨i,_,rfl⟩ | rfl
    · exact hf
    · exact ht i
    · exact hs
  simpa [assemble,steps] using work_bound h

def Implements (m : Code n) (ρ : Reg n → ℝ) (T : Op n) :=
  valid ρ m ∧ compute ρ m = entries T

structure Correct (s : Schedule n) (H : Op n) (r D : ℝ) : Prop where
  start : Implements s.start (regs (entries H) r D 0) 1
  step : ∀ i (B : Op n), Implements (s.step i) (regs (entries H) r D (entries B))
    (TrialCost.update B (TrialCost.cols r D H i))
  finish : ∀ B : Op n, Implements s.finish (regs (entries H) r D (entries B)) (H * B)

theorem Correct.steps (h : s.Correct H r D) {l : List (Fin n)} (hl : l.Nodup) :
    validRun (entries H) r D (s.steps l) ∧
      ∃ B : Op n, run (entries H) r D (s.steps l) = entries B ∧
      TrialCost.gram (TrialCost.cols r D H) l.toFinset * B = 1 := by
  induction l with
  | nil =>
    refine ⟨⟨trivial,h.start.1⟩,1,h.start.2,?_⟩
    simp [TrialCost.gram]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hs,B,hB,hg⟩ := ih hl
    have hu := h.step i B
    rw [show s.steps (i :: l) = s.step i :: s.steps l by rfl,validRun,run,hB,
      List.toFinset_cons]
    exact ⟨⟨hs,hu.1⟩,_,hu.2,TrialCost.gram_update _ l.toFinset i
      (by simpa using hi) B hg⟩

theorem Correct.result (h : s.Correct H r D) :
    s.assemble.safe (entries H) r D ∧
      ∃ B : Op n, s.assemble.eval (entries H) r D = entries (H * B) ∧
        TrialCost.gram (TrialCost.cols r D H) Finset.univ * B = 1 := by
  obtain ⟨hs,B,hB,hg⟩ := h.steps (by simpa using List.nodup_finRange n : (List.finRange n).reverse.Nodup)
  have hf := h.finish B
  rw [Program.safe, Program.eval,assemble,validRun,run,hB]
  have he : (List.finRange n).reverse.toFinset = Finset.univ := by ext; simp
  rw [he] at hg
  exact ⟨⟨hs,hf.1⟩,B,hf.2,hg⟩

theorem Correct.eval_eq (h : s.Correct H r D) (hs : Probe.Sym H) :
    s.assemble.eval (entries H) r D = entries (Probe.clip r D H) := by
  obtain ⟨B,hB,hg⟩ := h.result.2
  rw [TrialCost.gram_cols hs] at hg
  have hi := left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (clip_unit hs r D)) hg
  rw [hB,Probe.clip,hi]

end Schedule
end GraphClustering.UniformClip
