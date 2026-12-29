module

public import CycleComputeCross

/-! Lemma 31. All corrected traces through order M from a single straight-line
program. Field gates count additions, subtractions, multiplications and
divisions with nonzero divisors. One square root of np is shared by every
order. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped Classical
namespace GraphClustering.Cycle
open Compute

variable {Ω : Type} {S : Set (Ω → ℝ)}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A bound for arbitrary finite row and column types. The inputs here
may also be registers available from an earlier stage of a larger program. -/
theorem cycles_from_entries (M : ℕ) (H : Ω → Matrix ι ι ℝ) (Y : Ω → Matrix ι κ ℝ)
    (hs : ∀ x, (H x).IsSymm)
    (hH : ∀ i j, (fun x => H x i j) ∈ S)
    (hY : ∀ i j, (fun x => Y x i j) ∈ S) :
    FitsAll S ((2 * (Fintype.card ι + Fintype.card κ + M) + 10)^42) 1
      (fun k : Fin M => fun x => cycle (k.val+1) (H x) (Y x)) := by
  let B := 2 * (Fintype.card ι + Fintype.card κ + M) + 10
  let z := (Fintype.card ι : ℝ) * Fintype.card κ
  have hz : 0 ≤ z := by unfold z; positivity
  have hb : 10 ≤ B := by unfold B; omega
  have hd : 2 * (Fintype.card ι + Fintype.card κ) ≤ B := by unfold B; omega
  refine FitsAll.mono (fitsAll_sqrt (b := B^41) (Fits.const S z) (fun _ => hz) _ ?_) ?_
  · intro k
    exact fits_cycle H Y hs hb hd
      (fun i j => Fits.input (Set.mem_insert_of_mem _ (hH i j)))
      (fun i j => Fits.input (Set.mem_insert_of_mem _ (hY i j)))
      (Fits.input (Set.mem_insert _ _)) _ (Nat.succ_pos _) (by unfold B; omega)
  · change 0 + Fintype.card (Fin M) * B^41 ≤ B^42
    rw [zero_add, Fintype.card_fin, pow_succ' B 41]
    exact Nat.mul_le_mul_right _ (by unfold B; omega)

/-- The domain of admissible input pairs for a fixed matrix shape. -/
structure ScoreInput (n p : ℕ) where
  H : Matrix (Fin n) (Fin n) ℝ
  Y : Matrix (Fin n) (Fin p) ℝ
  symmetric : H.IsSymm

/-- Only the scalar entries of H and Y are initially supplied. Fixed
real literals are allowed by the straight-line model. -/
def scoreEntries (n p : ℕ) : Set (ScoreInput n p → ℝ) :=
  Set.range (fun e : Fin n × Fin n => fun x : ScoreInput n p => x.H e.1 e.2) ∪
  Set.range (fun e : Fin n × Fin p => fun x : ScoreInput n p => x.Y e.1 e.2)

/-- Lemma 31. The same program for fixed n, p, M works on all real
symmetric H and all Y. Its outputs start with orders one and two. -/
theorem lemma31 (n p M : ℕ) :
    FitsAll (scoreEntries n p) ((2*(n+p+M)+10)^42) 1
      (fun k : Fin M => fun x => cycle (k.val+1) x.H x.Y) := by
  simpa only [Fintype.card_fin] using
    (cycles_from_entries (S := scoreEntries n p) M ScoreInput.H ScoreInput.Y
      ScoreInput.symmetric (fun i j => Or.inl ⟨(i,j),rfl⟩) (fun i j => Or.inr ⟨(i,j),rfl⟩))

end GraphClustering.Cycle
end
