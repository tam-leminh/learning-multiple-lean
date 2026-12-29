module
public import CycleScaleShell
public import CycleSearchComparison

/-! Two coordinates per replicate with the same noise. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace GraphClustering.Cycle.ScaleData

variable {n p m j h : ℕ} {u l ε B : ℝ}

abbrev Sample (m n p : ℕ) := Fin m → Fin n × Fin p → ℝ

def coordinates (D : ℕ) (A : Fin m → ScaleData n p) (i : Fin m × Bool) :
    Coordinate (Fin n) (Fin p) :=
  if i.2 then
    ⟨(A i.1).H, (A i.1).symmH, (A i.1).ν, (A i.1).strength,
      (A i.1).X, (A i.1).U, fun _ => 1⟩
  else
    ⟨(A i.1).G, (A i.1).symmG, 0, le_refl _, 0, 0, throughOrder D⟩

def signs (i : Fin m × Bool) : ℝ := if i.2 then 1 else -1

def candidate (A : Fin m → ScaleData n p) (j : ℕ) (z : Sample m n p) : ℝ :=
  ∑ i, weightedScore (4^j) (fun _ => 1) (A i).H
    (noiseMatrix (z i) + shift (cycleScale (Fin n) (Fin p)) (A i).ν (A i).X (A i).U)

def purePrefix (A : Fin m → ScaleData n p) (h : ℕ) (z : Sample m n p) : ℝ :=
  ∑ i, weightedScore (4^h) (fun _ => 1) (A i).G (noiseMatrix (z i))

def center (A : Fin m → ScaleData n p) (j : ℕ) : ℝ :=
  ∑ i, prefixMean (4^j) (A i).level

def compVar (A : Fin m → ScaleData n p) (j h : ℕ) : ℝ :=
  let c := coordinates (4^h) A
  replicateForm Prod.fst signs (fun i r => Coordinate.comparison (4^j) (c i) (c r))

private theorem comp_swap (M : ℕ) (a b : ℕ → ℝ) (H G : Path.Mat n) :
    comparisonCov M a b H G = comparisonCov M b a G H := by
  unfold comparisonCov
  rw [Matrix.trace_mul_comm H G]
  exact sum_congr rfl fun k _ => by rw [mul_comm (a k) (b k)]

theorem compVar_eq (A : Fin m → ScaleData n p) (j h : ℕ) :
    compVar A j h = ∑ i, differenceVariance (4^j) (4^h) (A i).H (A i).G := by
  simp only [compVar, replicateForm, Fintype.sum_prod_type, Fintype.sum_bool]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  simp [signs, Coordinate.comparison, coordinates, differenceVariance]
  rw [comp_swap _ (throughOrder _) (fun _ => 1) (A i).G (A i).H]
  ring

private theorem short_score (H : Path.Mat n) (Y : Matrix (Fin n) (Fin p) ℝ)
    {D M : ℕ} (hle : D ≤ M) :
    weightedScore M (throughOrder D) H Y = weightedScore D (fun _ => 1) H Y := by
  have hf : (Icc 3 M).filter (fun k => k ≤ D) = Icc 3 D := by
    ext k
    simp only [mem_filter,mem_Icc]
    omega
  unfold weightedScore
  rw [← hf,sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases h : k ≤ D <;> simp [throughOrder,h]

theorem centered_eq (A : Fin m → ScaleData n p) (hle : h ≤ j) (z : Sample m n p) :
    (∑ i : Fin m × Bool, signs i * (coordinates (4^h) A i).centered (4^j) (z i.1)) =
      candidate A j z - center A j - purePrefix A h z := by
  have hz : weightedMean (4^j) (throughOrder (4^h)) 0 = 0 := by
    apply sum_eq_zero
    intro k hk
    have hk' : k ≠ 0 := by have := mem_Icc.mp hk; omega
    rw [zero_pow hk',mul_zero]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, candidate, purePrefix,
    center, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [signs, coordinates, Coordinate.centered, Coordinate.value, Coordinate.level,
    Coordinate.offset, signal, shift, hz, short_score _ _ (Nat.pow_le_pow_right
      (by decide : 0 < (4:ℕ)) hle)]
  simp [weightedMean, prefixMean, level, signal, div_eq_mul_inv, mul_comm, sub_eq_add_neg]

end GraphClustering.Cycle.ScaleData
end
