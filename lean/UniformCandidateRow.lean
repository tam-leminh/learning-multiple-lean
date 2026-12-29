module

public import UniformCandidateProgram

/-! Eligibility and safety for one candidate. The supplied strength is
used as a divisor only after its positivity has been tested. -/

@[expose] public section
namespace GraphClustering.UniformCandidate
open Degree CandidateNet Inference Cube NetEval
open CandidateNet.Work (Args point pass Guard Strength)
open UniformTrial (prepare)
open scoped Classical

variable {ℓ n : ℕ} {B : ℝ} {F : Classes ℓ} {g : Given} {x : Args ℓ}
  {i : Index ℓ n}

theorem guard_iff (F : Classes ℓ) (B : ℝ) (g : Given) (x : Args ℓ) (i : Index ℓ n) :
    (generate ℓ n g).guard x
      (UniformTrial.read x.fit (rawBlock g i x) (point g i x) F.weak F.strong B) = true ↔
      pass g i x ∧ Guard (F.weak/2) F.strong B g i x := by
  have ht : g 0 = true → (point g i x).2.2 = x.info.interaction := by
    intro h
    simp [point,adjust,Work.raw,grid,h]
  have ha : ∀ v : UniformTrial.Input ℓ → ℝ,
      ((UniformTrial.tests ℓ).all (fun a => decide (a.1.eval v ≤ a.2.eval v))) = true ↔
        UniformTrial.passes v (UniformTrial.tests ℓ) := by
    intro v
    simp only [List.all_eq_true,decide_eq_true_eq,UniformTrial.passes]
  simp only [Program.guard,generate,Bool.and_eq_true,ha,passes_iff,read_moment,Guard]
  rw [and_iff_right ht]
  by_cases h₁ : g 1 = true <;> by_cases h₂ : g 2 = true <;> simp [h₁,h₂,and_assoc]

theorem last_iff (F : Classes ℓ) (B : ℝ) (g : Given) (x : Args ℓ) (i : Index ℓ n) :
    (generate ℓ n g).last x
      (UniformTrial.read x.fit (rawBlock g i x) (point g i x) F.weak F.strong B) = true ↔
      Strength g i x := by
  simp only [Program.last,generate,read_slot,Energy.generate_eval,Strength]
  cases h : g 1 <;> simp

variable [NeZero ℓ]

theorem check_safe (S : Setup F B) (g : Given) (hn : 0 < n) (hR : F.R+1 < (n:ℝ))
    (hx : InBox (F.δ/2) (F.R+1) x.fit) (i : Index ℓ n) :
    (generate ℓ n g).checkSafe F B x (prepare i) := by
  have hd := half_pos F.positive
  rw [Program.checkSafe]
  simp only [show (generate ℓ n g).flags = g from rfl,registers_eq F B g hd hx]
  have hh := UniformTrial.safe (u := rawBlock g i x) (e := point g i x)
    (w := F.weak) (s := F.strong) (B := B) hd hx
  refine ⟨UniformTrial.prepared_safe hd hx hn i,hh.1,moment_safe _,
    hh.2.2.1.2.1,?_⟩
  intro h hs
  have hg := ((guard_iff F B g x i).mp h).2
  refine ⟨sq_pos_of_pos (hg.2.2.1 hs),?_⟩
  rw [read_slot]
  exact Energy.generate_safe
    ⟨⟨hn,by decide,_,_,hd,hx,hR⟩,sub_pos.mpr (hg.1.subcritical.trans_lt S.upper)⟩

omit [NeZero ℓ] in
theorem check_eq (F : Classes ℓ) (B : ℝ) (g : Given)
    (hx : InBox (F.δ/2) (F.R+1) x.fit) (i : Index ℓ n) :
    (generate ℓ n g).check F B x (prepare i) =
      (entry x.fit (F.weak/2) F.strong B g x.info (x.M * x.s^2) i).map (Work.pack x) := by
  have he : entry x.fit (F.weak/2) F.strong B g x.info (x.M * x.s^2) i =
      if pass g i x then
        if Accept n x.fit (F.weak/2) F.strong B g x.info (x.M * x.s^2) (point g i x)
        then some (point g i x) else none
      else none := rfl
  unfold Program.check
  rw [he]
  simp only [show (generate ℓ n g).flags = g from rfl,
    registers_eq F B g (half_pos F.positive) hx,guard_iff,last_iff,read_packet,
    Work.accept_iff]
  split_ifs <;> first | rfl | tauto

end GraphClustering.UniformCandidate
