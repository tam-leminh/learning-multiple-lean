module

public import CycleDAG
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Compute a table of coefficients using traces of successive matrix
powers. Both tables persist from one iteration to the next. This
prevents recursive recomputation of earlier coefficients. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Compute
open Finset Matrix

variable {X ι : Type*} [Fintype ι] {S T : Set (X → ℝ)} {b : ℕ}

theorem fits_matrix (A : X → Matrix ι ι ℝ)
    (hA : ∀ i j, Fits S b (fun x => A x i j)) :
    FitsAll S ((Fintype.card ι)^2 * b) 0
      (fun u : ι × ι => fun x => A x u.1 u.2) := by
  rw [sq, ← Fintype.card_prod]
  exact FitsAll.of_fits _ fun u => hA _ _

/-- If the matrix entries are already available, charge only the scalar
products needed for one matrix multiplication. -/
theorem fits_matMul (A B : X → Matrix ι ι ℝ)
    (hA : ∀ i j, (fun x => A x i j) ∈ S)
    (hB : ∀ i j, (fun x => B x i j) ∈ S) :
    FitsAll S ((Fintype.card ι)^2 * (2 * Fintype.card ι)) 0
      (fun u : ι × ι => fun x => (A x * B x) u.1 u.2) := by
  apply fits_matrix (fun x => A x * B x)
  intro i j
  rw [Nat.mul_comm 2]
  exact (Fits.sum_univ (fun k x => A x i k * B x k j)
    (fun k => (Fits.input (hA i k)).mul (Fits.input (hB k j)))).congr
    (fun _ => Matrix.mul_apply.symm)

theorem fits_trace (A : X → Matrix ι ι ℝ)
    (hA : ∀ i, (fun x => A x i i) ∈ S) :
    Fits S (Fintype.card ι) (fun x => (A x).trace) := by
  have h := Fits.sum_univ (fun i x => A x i i) (fun i => Fits.input (hA i))
  rw [Nat.mul_one] at h
  exact h

/-- Field-operation count for d by d inputs of entry cost b, through
order k. The second term covers the matrix products and the triangular
coefficient recurrence. -/
def traceCost (b k d : ℕ) := d^2 * b + k * (d^2 * (2*d) + (k+1)*(d+2) + 1)

variable [DecidableEq ι]

private theorem fits_next (A : X → Matrix ι ι ℝ) (r : ℝ) (c : X → ℕ → ℝ)
    (hs : ∀ x (k : ℕ), c x (k+1) = (r / (↑k + 1)) *
      ∑ i ∈ range (k+1), (A x ^ (i+1)).trace * c x (k-i))
    (k : ℕ)
    (hp : ∀ i ≤ k, ∀ u v, (fun x => (A x ^ (i+1)) u v) ∈ S)
    (hc : ∀ i ≤ k, (fun x => c x i) ∈ S) :
    Fits S ((k+1)*(Fintype.card ι+2)+1) (fun x => c x (k+1)) := by
  have h := Fits.sum (range (k+1)) (fun i x => (A x ^ (i+1)).trace * c x (k-i))
    (fun i hi => (fits_trace (fun x => A x ^ (i+1))
      (fun u => hp i (Nat.le_of_lt_succ (mem_range.mp hi)) u u)).mul
        (Fits.input (hc _ (Nat.sub_le k i))))
  rw [card_range] at h
  have h' := (Fits.const S (r / (↑k + 1))).mul h
  rw [Nat.zero_add] at h'
  exact h'.congr fun x => (hs x k).symm

theorem trace_table (A : X → Matrix ι ι ℝ) (r : ℝ) (c : X → ℕ → ℝ)
    (hA : ∀ i j, Fits S b (fun x => A x i j))
    (h0 : ∀ x, c x 0 = 1)
    (hs : ∀ x (k : ℕ), c x (k+1) = (r / (↑k + 1)) *
      ∑ i ∈ range (k+1), (A x ^ (i+1)).trace * c x (k-i))
    (k : ℕ) :
    ∃ T, Run S (traceCost b k (Fintype.card ι)) 0 T ∧
      (∀ i ≤ k, ∀ u v, (fun x => (A x ^ (i+1)) u v) ∈ T) ∧
      ∀ i ≤ k, (fun x => c x i) ∈ T := by
  induction k with
  | zero =>
    obtain ⟨T,hT,ht⟩ := fits_matrix A hA
    refine ⟨T,by simpa [traceCost] using hT,?_,?_⟩
    · intro i hi u v
      simpa [Nat.eq_zero_of_le_zero hi] using ht (u,v)
    · intro i hi
      simpa [Nat.eq_zero_of_le_zero hi, h0] using hT.const 1
  | succ k ih =>
    obtain ⟨T,hT,hp,hc⟩ := ih
    have h1 (u v) : (fun x => A x u v) ∈ T := by simpa using hp 0 (Nat.zero_le _) u v
    have hmul := fits_matMul (fun x => A x ^ (k+1)) A (hp k le_rfl) h1
    obtain ⟨U,hU,htu,hu⟩ := hT.extendAll hmul Set.Subset.rfl
    obtain ⟨W,hW,huw,hw⟩ := hU.extend (fits_next A r c hs k hp hc) htu
    refine ⟨W,?_,?_,?_⟩

    · refine hW.pad ?_ le_rfl
      let d := Fintype.card ι
      let C := d^2 * (2*d)
      have hstep : C + (k+1)*(d+2) + 1 ≤ C + (k+1+1)*(d+2) + 1 :=
        Nat.succ_le_succ (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.le_succ (k+1))) _)
      have htotal := Nat.mul_le_mul_left k hstep
      change d^2*b + k*(C + (k+1)*(d+2) + 1) + C + ((k+1)*(d+2) + 1) ≤
        d^2*b + (k+1)*(C + (k+1+1)*(d+2) + 1)
      rw [Nat.succ_mul k (C + (k+1+1)*(d+2) + 1)]
      omega
    · intro i hi u v
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · rw [show (fun x => (A x ^ (k+1+1)) u v) =
            (fun x => (A x ^ (k+1) * A x) u v) from funext fun x => by rw [pow_succ]]
        exact huw (hu (u,v))
      · exact huw (htu (hp i (Nat.le_of_lt_succ h) u v))
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact hw
      · exact huw (htu (hc i (Nat.le_of_lt_succ h)))

/-- The entire output table through order k uses one straight-line
program. No square roots occur in this stage. -/
theorem fitsAll_traceRec (A : X → Matrix ι ι ℝ) (r : ℝ) (c : X → ℕ → ℝ)
    (hA : ∀ i j, Fits S b (fun x => A x i j))
    (h0 : ∀ x, c x 0 = 1)
    (hs : ∀ x (k : ℕ), c x (k+1) = (r / (↑k + 1)) *
      ∑ i ∈ range (k+1), (A x ^ (i+1)).trace * c x (k-i))
    (k : ℕ) : FitsAll S (traceCost b k (Fintype.card ι)) 0
      (fun i : Fin (k+1) => fun x => c x i.val) := by
  obtain ⟨T,hT,_,ht⟩ := trace_table A r c hA h0 hs k
  exact ⟨T,hT,fun i => ht i.val (Nat.le_of_lt_succ i.isLt)⟩

theorem fits_traceRec (A : X → Matrix ι ι ℝ) (r : ℝ) (c : X → ℕ → ℝ)
    (hA : ∀ i j, Fits S b (fun x => A x i j))
    (h0 : ∀ x, c x 0 = 1)
    (hs : ∀ x (k : ℕ), c x (k+1) = (r / (↑k + 1)) *
      ∑ i ∈ range (k+1), (A x ^ (i+1)).trace * c x (k-i))
    (k : ℕ) : Fits S (traceCost b k (Fintype.card ι)) (fun x => c x k) :=
  (fitsAll_traceRec A r c hA h0 hs k).get (Fin.last k)

end GraphClustering.Cycle.Compute
end
