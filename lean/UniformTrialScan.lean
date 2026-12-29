module

public import UniformEnumeration
public import UniformTrialPass

/-! The ordered scan given one Boolean per trial for the remaining matrix
and probe tests. Work here excludes computing those Boolean inputs. -/

@[expose] public section
namespace GraphClustering.UniformTrial

open Degree Inference TrialSearch
variable {ℓ n p R : ℕ}

def scanWork (ℓ n : ℕ) :=
  1 + ((Uniform.trials ℓ n).map (fun j => work j.2 + 3)).sum

theorem scan_bound (ℓ n : ℕ) :
    scanWork ℓ n ≤ 1 + (n+1) * CandidateNet.Work.meshSize ℓ n *
      ((Fintype.card (Input ℓ) * (18*ℓ+23) + testWork ℓ) * (n+1) + 3) := by
  let D := (Fintype.card (Input ℓ) * (18*ℓ+23) + testWork ℓ) * (n+1) + 3
  have h (xs : List (Slot ℓ n)) :
      (xs.map (fun j => work j.2 + 3)).sum ≤ xs.length * D := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ D]
      exact Nat.add_le_add (Nat.add_le_add_right (polynomial j.2) 3) ih
  rw [← Uniform.trials_count]
  exact Nat.add_le_add_left (h _) 1

noncomputable section
open scoped Classical

def flag (x : Input ℓ → ℝ) :=
  (tests ℓ).all fun a => decide (a.1.eval x ≤ a.2.eval x)

theorem flag_iff (x : Input ℓ → ℝ) : flag x = true ↔ passes x (tests ℓ) := by
  simp only [flag,List.all_eq_true,decide_eq_true_eq,passes]

variable [NeZero ℓ]

def firstSlot (F : Classes ℓ) (B : ℝ) (ξ : Param ℓ) (bits : Slot ℓ n → Bool) :=
  let x := fun j : Slot ℓ n => load F B ξ ∘ prepare j.2
  (Uniform.trials ℓ n).find? fun j => flag (x j) && bits j

def answer (F : Classes ℓ) (B : ℝ) (ξ : Param ℓ) (bits : Slot ℓ n → Bool) :=
  let x := fun j : Slot ℓ n => load F B ξ ∘ prepare j.2
  let j := firstSlot F B ξ bits
  (j,j.elim 0 fun i => (clipExpr (cov ℓ)).eval (x i))

def evaluate (F : Classes ℓ) (B : ℝ) (ξ : Param ℓ) (bits : Slot ℓ n → Bool) :=
  (answer F B ξ bits).2

theorem first_eq (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params) (hn : 0 < n)
    (g : Graph n) (J : Fin n → Fin ℓ) (colors : GraphApprox.Colors n B₂ R)
    (Y : Angular.Data n p) (z : TrialRandom ℓ n p) (bits : Slot ℓ n → Bool)
    (h : ∀ j : Slot ℓ n,
              let e := candidate (CandidateNet.fit F g) j.2
              let A := GraphApprox.rawMatrix F B₂ colors g J e
              let H := Path.normalized A
              bits j = true ↔ 1/2 ≤ Path.Z A ∧ (H^4).trace ≤ K*n ∧
                accepts t r (Replicate.operator H) (z.2 j) (attenuated (level Λ j.1) Y z.1)) :
    firstSlot F B₁ (CandidateNet.fit F g) bits =
      winner F B₁ B₂ K Λ r t g J colors Y z := by
  dsimp only at h
  have ht (j : Slot ℓ n) := trial F B₁ (half_pos F.positive) (CandidateNet.fit_box F hn g) hn j.2
  have he : (fun j : Slot ℓ n =>
      flag (load F B₁ (CandidateNet.fit F g) ∘ prepare j.2) && bits j) =
      (fun j => decide (scan F B₁ B₂ K Λ r t g J colors Y z j)) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,flag_iff,(ht j).2.2.2.1,h j,decide_eq_true_eq]
    rfl
  unfold firstSlot
  dsimp only
  rw [he,Uniform.trials_order]
  rfl

theorem scan_eq (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params) (hn : 0 < n)
    (g : Graph n) (J : Fin n → Fin ℓ) (colors : GraphApprox.Colors n B₂ R)
    (Y : Angular.Data n p) (z : TrialRandom ℓ n p) (bits : Slot ℓ n → Bool)
    (h : ∀ j : Slot ℓ n,
              let e := candidate (CandidateNet.fit F g) j.2
              let A := GraphApprox.rawMatrix F B₂ colors g J e
              let H := Path.normalized A
              bits j = true ↔ 1/2 ≤ Path.Z A ∧ (H^4).trace ≤ K*n ∧
                accepts t r (Replicate.operator H) (z.2 j) (attenuated (level Λ j.1) Y z.1)) :
    evaluate F B₁ (CandidateNet.fit F g) bits =
      report F g (winner F B₁ B₂ K Λ r t g J colors Y z) := by
  dsimp only at h
  have ht (j : Slot ℓ n) := trial F B₁ (half_pos F.positive) (CandidateNet.fit_box F hn g) hn j.2
  dsimp only [evaluate,answer]
  rw [first_eq F B₁ B₂ K Λ r t hn g J colors Y z bits h]
  change (winner F B₁ B₂ K Λ r t g J colors Y z).elim _ _ = _
  cases winner F B₁ B₂ K Λ r t g J colors Y z with
  | none => norm_num [report,ShortSearch.clip]
  | some j => exact (ht j).2.2.2.2

end
end GraphClustering.UniformTrial
