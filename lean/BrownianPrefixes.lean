module

public import BrownianGrid
public import CycleScaleCov

/-! Prefix covariance when a replicate reuses its matrix. The Gaussian time includes all replicates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.Coupling
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GaussianPath

variable {I : Type} [Fintype I]
variable {m n M : ℕ} {κ : Type} {order : I → ℕ}
variable {A : I × Fin m → Coordinate (Fin n) κ}


def time (m j : ℕ) : ℝ≥0 := ⟨cycleTime m j,by unfold cycleTime; positivity⟩

theorem time_mono (m : ℕ) : Monotone (time m) := by
  intro i j hij
  change cycleTime m i ≤ cycleTime m j
  unfold cycleTime
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
  · exact Icc_subset_Icc le_rfl (Nat.pow_le_pow_right (by decide) hij)
  · exact fun _ _ _ => by positivity

theorem time_min (m i j : ℕ) :
    (m:ℝ)*prefixMean (4^min i j) 1 = (min (time m i) (time m j) : ℝ≥0) := by
  rw [← (time_mono m).map_min]
  change _ = cycleTime m (min i j)
  simp only [prefixMean,cycleTime,one_pow]

theorem comparison_min [NeZero n] {H : Path.Mat n} (hH : (H^2).trace = (n:ℝ))
    {a b : ℕ} (ha : 4^a ≤ M) :
    comparisonCov M (throughOrder (4^a)) (throughOrder (4^b)) H H =
      prefixMean (4^min a b) 1 := by
  have ht : 4^min a b = min (4^a) (4^b) :=
    (show Monotone (fun a : ℕ => (4:ℕ)^a) from
      fun _ _ h => Nat.pow_le_pow_right (by decide) h).map_min
  rw [ht,← comparison_short hH ((min_le_left _ _).trans ha)]
  apply sum_congr rfl
  intro k _
  by_cases h : k ≤ 4^a <;> by_cases h' : k ≤ 4^b <;>
    simp [throughOrder,h,h',le_min_iff]

structure Prefix (M : ℕ) (A : I × Fin m → Coordinate (Fin n) κ) (order : I → ℕ) : Prop where
  range : ∀ i, 4^(order i) ≤ M
  same : ∀ i j r, (A (i,r)).H = (A (j,r)).H
  trace : ∀ i r, ((A (i,r)).H^2).trace = n
  weights : ∀ i r, (A (i,r)).c = throughOrder (4^order i)

omit [Fintype I] in
theorem Prefix.comparison [NeZero n] (h : Prefix M A order) (i j : I) (r : Fin m) :
    Coordinate.comparison M (A (i,r)) (A (j,r)) = prefixMean (4^min (order i) (order j)) 1 := by
  rw [Coordinate.comparison,h.weights,h.weights,h.same i j r]
  exact comparison_min (h.trace j r) (h.range i)

theorem Prefix.variance [NeZero n] (h : Prefix M A order) (b : I → ℝ) :
    comparisonVar M A Prod.snd (fun ir => b ir.1) = energy (fun i => time m (order i)) b := by
  simp only [comparisonVar,replicateForm,Fintype.sum_prod_type,sum_ite_eq,mem_univ,ite_true,energy]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [h.comparison,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← time_min]
  ring

end GraphClustering.GaussianPath
end
