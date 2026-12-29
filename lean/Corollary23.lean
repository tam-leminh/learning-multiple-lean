module

public import BrownianCompare
public import ReplicateScores

/-! Corollary 23(ii). Sums of centered cycle prefixes and their comparison at the Brownian times. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.Coupling
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GaussianPath

variable {I : Type} [Fintype I]
variable {m n M : ℕ} {κ : Type} {order : I → ℕ}
variable {A : I × Fin m → Coordinate (Fin n) κ}
variable [Fintype κ]


def centeredSum (A : I × Fin m → Coordinate (Fin n) κ) (order : I → ℕ)
    (z : Blocks (Fin m) n κ) (i : I) :=
  ∑ r : Fin m, (weightedScore (4^order i) (fun _ => 1) (A (i,r)).H
      (noiseMatrix (z r) + (A (i,r)).offset) - prefixMean (4^order i) (A (i,r)).level)

def pureSum (A : I × Fin m → Coordinate (Fin n) κ) (order : I → ℕ)
    (z : Blocks (Fin m) n κ) (i : I) :=
  ∑ r : Fin m, weightedScore (4^order i) (fun _ => 1) (A (i,r)).H (noiseMatrix (z r))

theorem truncate {a : ℕ} (ha : a ≤ M) (H : Path.Mat n) (Y : Matrix (Fin n) κ ℝ) :
    weightedScore M (throughOrder a) H Y = weightedScore a (fun _ => 1) H Y := by
  unfold weightedScore
  rw [← Replicate.truncate_order ha]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem Prefix.centered (h : Prefix M A order) (z : Blocks (Fin m) n κ) (i : I) :
    (∑ r : Fin m, shifted M A Prod.snd z (i,r)) = centeredSum A order z i := by
  unfold centeredSum
  refine sum_congr rfl fun r _ => ?_
  rw [shifted,Coordinate.centered,Coordinate.value,h.weights,truncate (h.range i),
    Replicate.short_mean (h.range i)]

omit [Fintype I] in
theorem Prefix.pure (h : Prefix M A order) (z : Blocks (Fin m) n κ) (i : I) :
    (∑ r : Fin m, plain M A Prod.snd z (i,r)) = pureSum A order z i := by
  unfold pureSum
  refine sum_congr rfl fun r _ => ?_
  rw [plain,h.weights,truncate (h.range i)]

/-- Every replicate may use its own matrix. The index set may include
the zero prefix and repeated times. -/
theorem corollary23_path [NeZero n] (h : Prefix M A order) :
    (∀ z i, (∑ r : Fin m, shifted M A Prod.snd z (i,r)) = centeredSum A order z i ∧
      (∑ r : Fin m, plain M A Prod.snd z (i,r)) = pureSum A order z i) ∧
    HasLaw (compare M A) (grid (fun i => time m (order i)))
      (noise (comparisonIndex (Fin n) (Fin m) M)) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}, IsBrownianReal W P →
      (noise (comparisonIndex (Fin n) (Fin m) M)).map (compare M A) =
        P.map (fun ω i => W (time m (order i)) ω) :=
  ⟨fun z i => ⟨h.centered z i,h.pure z i⟩,h.law,fun hw => h.same_grid hw.toIsPreBrownianReal⟩

end GraphClustering.GaussianPath
end
