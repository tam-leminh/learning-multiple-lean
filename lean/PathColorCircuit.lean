module

public import PathColorDP

/-! Appendix N, Step 7. Joint computation of the exact function approximate.
All repetitions and lengths are included in the operation count. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Cycle.Compute
open scoped Classical
namespace GraphClustering.Path.Color

variable {n j L R T : ℕ} {Ω : Type} {S : Set (Ω → ℝ)}


variable {b : ℕ}

theorem collect_all {α β : Type} (s : Finset α) (F : α → β → Ω → ℝ)
    (h : ∀ i, FitsAll S b 0 (F i)) :
    ∃ U, Run S (s.card*b) 0 U ∧ ∀ i ∈ s, ∀ j, F i j ∈ U := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, by rw [card_empty, zero_mul]; exact .nil, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U,hU,hu⟩ := ih
    obtain ⟨V,hV,hUV,hv⟩ := hU.extendAll (h i) hU.inputs
    refine ⟨V, ?_, ?_⟩
    · rw [card_insert_of_notMem hi, Nat.succ_mul]
      exact hV
    intro i' hi' j
    rcases mem_insert.mp hi' with rfl|hin
    · exact hv _
    exact hUV (hu i' hin j)

theorem estimateCost_mono {j : ℕ} (hj : j ≤ L) : estimateCost n j b ≤ estimateCost n L b := by
  unfold estimateCost tableCost
  gcongr

def drawCost (n L R b : ℕ) := L * R * estimateCost n L b

def approxCost (n L R b : ℕ) := drawCost n L R b + n^2 * (L * (L+(R+1)+2))

variable {d : Ω → Data n} {C : Ω → Draws n L R} {t : Ω → ℝ}

def DrawInputs (S : Set (Ω → ℝ)) (b : ℕ) (C : Ω → Draws n L R) : Prop :=
  ∀ k i, ColorInputs S b (fun x => C x k i)

theorem draw_tables (hW : ∀ i j, (fun x => centered (d x) i j) ∈ S)
    (hc : DrawInputs S b C) :
    ∃ U, Run S (drawCost n L R b) 0 U ∧
      ∀ k i v w, (fun x => estimate (centered (d x)) (C x k i) v w) ∈ U := by
  let F := fun p : Fin L × Fin R => fun e : Fin n × Fin n => fun x =>
    estimate (centered (d x)) (C x p.1 p.2) e.1 e.2
  have h (p : Fin L × Fin R) : FitsAll S (estimateCost n L b) 0 (F p) :=
    (fitsAll_estimate hW (hc p.1 p.2)).mono (estimateCost_mono p.1.isLt)
  obtain ⟨U,hU,hu⟩ := collect_all univ F h
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hU
  exact ⟨U,hU,fun k i v w => hu (k,i) (mem_univ _) (v,w)⟩

theorem fits_mean {k : Fin L} (v w : Fin n)
    (he : ∀ i, (fun x => estimate (centered (d x)) (C x k i) v w) ∈ S) :
    Fits S (R+1) (fun x => matrixMean (centered (d x)) (C x k) v w) := by
  have h := Fits.sum_univ _ (fun i => Fits.input (he i))
  rw [Fintype.card_fin, Nat.mul_one] at h
  exact (h.mul (Fits.const _ (R:ℝ)⁻¹)).congr fun _ => (div_eq_mul_inv ..).symm

theorem fits_combine (ht : t ∈ S) (v w : Fin n)
    (he : ∀ k i, (fun x => estimate (centered (d x)) (C x k i) v w) ∈ S) :
    Fits S (L * (L+(R+1)+2)) (fun x => approximate (d x) (C x) (t x) v w) := by
  have hh (k : Fin L) : Fits S L (fun x => t x ^ (k.val+1)) :=
    ((Fits.input ht).pow _).mono (by simp)
  have h := Fits.sum_univ _ (fun k => (hh k).mul (fits_mean v w (he k)))
  rw [Fintype.card_fin] at h
  exact h

/-- All ordered entries of approximate, using the common colorings in
both directions. Set b = 0 if the one-hot entries are supplied. -/
theorem fitsAll_approximate (hW : ∀ i j, (fun x => centered (d x) i j) ∈ S)
    (hc : DrawInputs S b C) (ht : t ∈ S) :
    FitsAll S (approxCost n L R b) 0
      (fun e : Fin n × Fin n => fun x => approximate (d x) (C x) (t x) e.1 e.2) := by
  obtain ⟨U,hU,hu⟩ := draw_tables hW hc
  have h := FitsAll.of_fits _ (fun e : Fin n × Fin n =>
    fits_combine (hU.inputs ht) e.1 e.2 (fun k i => hu k i e.1 e.2))
  obtain ⟨V,hV,_,hv⟩ := hU.extendAll h Set.Subset.rfl
  refine ⟨V, ?_, hv⟩
  rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at hV
  exact hV

end GraphClustering.Path.Color
end
