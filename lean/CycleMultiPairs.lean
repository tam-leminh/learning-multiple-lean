module

public import CycleMultiHermite
public import CycleMean

/-! Each Gaussian entry is paired separately, and only between traces
using the same replicate. The multiplicity d j counts labelled choices. -/

@[expose] public section
open ProbabilityTheory MeasureTheory Finset
namespace GraphClustering.Cycle.Multi
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem total_drop (d : I → ℕ) (i j : I) (hi : 0 < d i) :
    (∑ t, lower (lower d i) j t) < ∑ t, d t := by
  have h (a : I → ℕ) (u v : I) : lower a u v ≤ a v := by
    simp only [lower, Function.update_apply]
    split
    · subst v; omega
    · rfl
  apply sum_lt_sum (fun t _ => (h _ j t).trans (h d i t))
  refine ⟨i, mem_univ i, (h _ j i).trans_lt ?_⟩
  simp only [lower, Function.update_self]
  omega

/-- Choose a remaining position, and then its mate on a different trace.
The empty choice contributes one. No factor is allowed to pair with itself. -/
def crossCount (d : I → ℕ) : ℕ :=
  if h : ∃ i, 0 < d i then
    ∑ j ∈ univ.erase h.choose, d j * crossCount (lower (lower d h.choose) j)
  else 1
termination_by ∑ t, d t
decreasing_by exact total_drop d h.choose _ h.choose_spec

theorem integral_heProduct (d : I → ℕ) :
    (∫ x, heProduct d x ∂gaussianReal 0 1) = crossCount d := by
  rw [crossCount]
  split_ifs with h
  · rw [integral_heProduct_step d h.choose h.choose_spec, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, integral_heProduct (lower (lower d h.choose) j)]
  · push Not at h
    have hz (i : I) : d i = 0 := Nat.eq_zero_of_le_zero (h i)
    simp [heProduct, hz, He]
termination_by ∑ t, d t
decreasing_by exact total_drop d h.choose _ h.choose_spec

variable {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β]

def byEntry (s : I → R) (d : I → β → ℕ) (r : R) (b : β) (i : I) : ℕ :=
  if s i = r then d i b else 0

omit [DecidableEq I] in
private theorem regroup (s : I → R) (d : I → β → ℕ) (z : R → β → ℝ) :
    (∏ i, ∏ b, He (d i b) (z (s i) b)) =
      ∏ r, ∏ b, heProduct (byEntry s d r b) (z r b) := by
  simp only [heProduct]
  conv_rhs => arg 2; ext; rw [prod_comm]
  conv_rhs => rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_eq_single (s i)]
  · simp [byEntry]
  · intro r _ hr
    simp [byEntry, Ne.symm hr, He]
  · simp

omit [DecidableEq I] in
theorem integrable_replicates (s : I → R) (d : I → β → ℕ) :
    Integrable (fun z : R → β → ℝ => ∏ i, ∏ b, He (d i b) (z (s i) b))
      (Measure.pi (fun _ : R => noise β)) := by
  simp only [regroup s d]
  let _ : IsProbabilityMeasure (noise β) := by unfold noise; infer_instance
  have h (r : R) : Integrable (fun x : β → ℝ => ∏ b, heProduct (byEntry s d r b) (x b))
      (noise β) :=
    Integrable.fintype_prod (f := fun b => heProduct (byEntry s d r b))
      (μ := fun _ => gaussianReal 0 1) (fun _ => integrable_heProduct _)
  exact Integrable.fintype_prod (μ := fun _ : R => noise β) h

theorem integral_replicates (s : I → R) (d : I → β → ℕ) :
    (∫ z : R → β → ℝ, ∏ i, ∏ b, He (d i b) (z (s i) b)
      ∂Measure.pi (fun _ : R => noise β)) =
        ∏ r, ∏ b, (crossCount (byEntry s d r b) : ℝ) := by
  simp only [regroup s d]
  let _ : IsProbabilityMeasure (noise β) := by unfold noise; infer_instance
  rw [integral_fintype_prod_eq_prod (E := fun _ => β → ℝ)
    (fun r x => ∏ b, heProduct (byEntry s d r b) (x b))]
  refine prod_congr rfl fun r _ => ?_
  rw [noise, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (fun b => heProduct (byEntry s d r b))]
  simp only [integral_heProduct]

end
end GraphClustering.Cycle.Multi
