module

public import UniformCandidateCost
public import UniformCandidateRow
public import GraphSweepCost

/-! Uniform arithmetic computation of the ordered lists in Theorem 4(i),
starting from the fitted mixture and the supplied side information. -/

@[expose] public section
namespace GraphClustering.UniformCandidate

open Degree CandidateNet Inference Cube NetEval
open CandidateNet.Work (Args Packet meshSize)
open UniformTrial (prepare)

variable {ℓ n : ℕ} {B : ℝ} {F : Classes ℓ} {x : Args ℓ}

theorem visit_eq (n : ℕ) (g : Given) (hx : Work.Domain (F.δ/2) (F.R+1) x) :
    (generate ℓ n g).visit F B x = Work.canonical n (F.weak/2) F.strong B g x := by
  have hk : (generate ℓ n g).kept F B x =
      (Work.keptAt (Work.mesh ℓ n) (F.weak/2) F.strong B g x).map (Work.pack x) := by
    rw [Program.kept,show (generate ℓ n g).rows = (Uniform.indices ℓ n).map prepare from rfl,
      List.filterMap_map,Uniform.indices_mesh,Work.keptAt,List.map_filterMap]
    exact List.filterMap_congr rfl fun i _ => check_eq F B g hx.1 i
  rw [Program.visit,hk,Work.canonical]
  exact Work.select_ordered (separates ℓ) hx.radius _

theorem loop_eq (n : ℕ) (g : Given) (hx : Work.Domain (F.δ/2) (F.R+1) x) (k : ℕ) :
    (generate ℓ n g).loop F B k x =
      Work.canonicalSweep n (F.weak/2) F.strong B g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Program.loop,Work.canonicalSweep,visit_eq n g hx.halve,ih hx.halve]

theorem loop_safe [NeZero ℓ] (S : Setup F B) (g : Given) (hn : 0 < n) (hR : F.R+1 < (n:ℝ))
    (hx : Work.Domain (F.δ/2) (F.R+1) x) (k : ℕ) :
    (generate ℓ n g).loopSafe F B k x := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    refine ⟨by norm_num,⟨?_,?_⟩,ih hx.halve⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact check_safe S g hn hR hx.halve.1 i
    · intro e f
      exact (separates ℓ (x.halve.D*x.halve.s,e,f) hx.halve.radius).1

theorem correct [NeZero ℓ] (S : Setup F B) (g : Given) (hn : 0 < n) (hR : F.R+1 < (n:ℝ))
    (a : CandidateNet.Info) (G : Graph n) :
    let c := generate ℓ n g
    let η := CandidateNet.fit F G
    c.Safe S a η ∧ c.run S a η = GraphSweep.rows S g a G ∧ c.work S a η ≤ budget ℓ n := by
  have hx : Work.Domain (F.δ/2) (F.R+1)
      ⟨CandidateNet.fit F G,a,S.radius,S.separation,1⟩ :=
    ⟨CandidateNet.fit_box F hn G,zero_lt_one,S.diameter⟩
  refine ⟨⟨Uniform.Horizon.program_safe n,loop_safe S g hn hR hx _⟩,?_,work_le S g hn a _⟩
  rw [Program.run,Uniform.Horizon.run_eq hn]
  exact loop_eq n g hx _

open GraphSweepCost (Poly const rows)

theorem polynomial (ℓ : ℕ) : Poly (fun n _ => budget ℓ n) := by
  have h := rows.add (const 1)
  have h₁ : Poly (fun n _ => meshSize ℓ n) := by
    have hh := (((const 2).mul rows).add (const 1)).pow ℓ
    exact (((hh.mul hh).mul (const 2)).mul h)
  have h₂ : Poly (fun n _ => totalWork ℓ n 4) := by
    have hh := (((rows.pow 4).add (const 1)).pow 2).add (h.pow 2)
    exact h.mul ((const (ℓ+1)).mul ((const (ℓ+1)).mul hh))
  have h₃ : Poly (fun n _ => rowBound ℓ n) :=
    (((((const 2).mul ((const (core ℓ)).mul h)).add (const (2 * (moment ℓ).ops))).add
      ((const 2).mul ((const 256).mul h₂))).add (const (12*ℓ))).add (const 128)
  have h₄ := (const 1).add (h₁.mul ((h₁.mul (const (2 * (separation ℓ).ops + 8))).add (const 9)))
  have h₅ : Poly (fun n _ => visitBound ℓ n) :=
    ((((h₁.mul h₃).add (const 1)).add h₄).add (h₁.mul (const (2*ℓ+8)))).add (const 16)
  exact (((const 2).mul ((const 64).mul (h.pow 2))).add (const 8)).add
    ((const 1).add (rows.mul (h₅.add (const 12))))

end GraphClustering.UniformCandidate
