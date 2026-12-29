module

public import UniformRawCacheStage

/-! Combined table evaluation. Each call of a scalar instruction is counted
at its evaluation site. Binding a result preserves its value for later uses. -/

@[expose] public section
noncomputable section
namespace GraphClustering.UniformRaw.Cache

open Degree GraphSample Inference
variable {ℓ n L R : ℕ}

def recurrence (d : UniformPathDP.Program n L R) (W : Path.Mat n)
    (H : UniformPathDP.Indicators n L R) (t : ℝ) : Step (Path.Mat n) :=
  ⟨d.run W H t, d.Safe W H t, d.work, 0, Nat.zero_le _⟩

variable (a : Program ℓ n L R) (F : Classes ℓ) (g : Graph n)
  (z : BitPosterior.Words n) (b : Path.Color.Bits n L R n) (e : Triple ℓ)

def execute : Step (Output n) :=
  next (setup a.setup F g z e) fun x =>
  next (colors a.colors b) fun h =>
  next (recurrence a.dp x.center h e.2.2) fun A =>
  next (merge a.setup x A) fun M =>
  finish a.finish M

theorem execute_value : (execute a F g z b e).value = a.run F g z b e := by
  simp only [execute,next_value,setup_value,colors_value,merge_value,finish_value]
  rfl

theorem execute_safe (h : a.Safe F g z b e) : (execute a F g z b e).safe := by
  simp only [execute,next_safe,setup_value,colors_value,merge_value]
  exact ⟨setup_safe _ _ _ _ _ h.1,colors_safe _ _ h.2.1,h.2.2.1,
    merge_safe _ _ _ _ _ _ h.1,finish_safe _ _ h.2.2.2⟩

theorem execute_work : (execute a F g z b e).work = a.work := by
  simp only [execute,next_work,setup_value,colors_value,finish_work,colors_work,recurrence]
  have h := stage_work a.setup F g z e (a.paths F g z b e) (prepared a.setup F g z e)
  change (setup a.setup F g z e).work + (a.colors.work + (a.dp.work +
    ((merge a.setup (prepared a.setup F g z e) (a.paths F g z b e)).work +
      a.finish.work))) = _
  rw [Program.work,← h]
  omega

theorem execute_bound :
    (execute a F g z b e).work + (execute a F g z b e).writes ≤ 2*a.work :=
  (paid _).trans_eq (by rw [execute_work])

end GraphClustering.UniformRaw.Cache
end
