module

public import UniformCandidate

/-! Bound the tagged output directly by the uniform program's work. -/

@[expose] public section
namespace GraphClustering.UniformCandidate

open Degree CandidateNet Inference Cube GraphSweep
open CandidateNet.Work (Args Packet)

variable {ℓ n : ℕ} {B : ℝ} {F : Classes ℓ}

theorem Program.loop_size (c : Program ℓ n) (F : Classes ℓ) (B : ℝ)
    (k j : ℕ) (x : Args ℓ) :
    (tag j (c.loop F B k x)).length + (c.loop F B k x).length ≤ c.loopCost F B k x := by
  induction k generalizing j x with
  | zero => simp [loop,loopCost,tag]
  | succ k ih =>
    rw [loop,tag,List.length_append,List.length_map,List.length_cons,loopCost,visitCost]
    have := ih (j+1) x.halve
    have hu := Nat.mul_le_mul_left (c.visit F B x.halve).length
      (show 1 ≤ 2*ℓ+8 by omega)
    rw [Nat.mul_one] at hu
    omega

theorem Program.run_size [NeZero ℓ] (c : Program ℓ n) (S : Setup F B)
    (a : CandidateNet.Info) (η : Param ℓ) (j : ℕ) :
    (tag j (c.run S a η)).length + (c.run S a η).length ≤ c.work S a η :=
  (c.loop_size _ _ _ _ _).trans (Nat.le_add_left _ _)

theorem rows_size [NeZero ℓ] (S : Setup F B) (g : Given) (hn : 0 < n)
    (a : CandidateNet.Info) (G : Graph n) :
    (tag 1 (rows S g a G)).length + (rows S g a G).length ≤ budget ℓ n := by
  have hx : Work.Domain (F.δ/2) (F.R+1)
      ⟨CandidateNet.fit F G,a,S.radius,S.separation,1⟩ :=
    ⟨CandidateNet.fit_box F hn G,zero_lt_one,S.diameter⟩
  have h := ((generate ℓ n g).run_size S a (CandidateNet.fit F G) 1).trans
    (work_le S g hn a _)
  rw [Program.run,Uniform.Horizon.run_eq hn,loop_eq n g hx] at h
  exact h

end GraphClustering.UniformCandidate
