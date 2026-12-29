module

public import ShortGaussianPath
public import Corollary23

/-! The whole comparison vector is linear in independent normal variables.
Different candidates at different levels can use different matrices. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortGaussian

open GraphClustering.Cycle GaussianPath

variable {I : Type} [Fintype I] {m n p M l : ℕ}
variable {A : I × Fin m → Coordinate (Fin n) (Fin p)} {v : I → ℕ}

abbrev Source (m n M : ℕ) := comparisonIndex (Fin n) (Fin m) M

def row (M : ℕ) (A : I × Fin m → Coordinate (Fin n) (Fin p)) (i : I)
    (k : Source m n M) := ∑ r, comparisonRow M A Prod.snd (i,r) k

omit [Fintype I] in
theorem compare_eq (M : ℕ) (A : I × Fin m → Coordinate (Fin n) (Fin p))
    (z : Source m n M → ℝ) (i : I) :
    GaussianPath.compare M A z i = ∑ k, row M A i k * z k := by
  simp only [GaussianPath.compare, comparisonGaussian, row, sum_mul]
  rw [sum_comm]

theorem noise_law {σ : Type} [Fintype σ] : HasGaussianLaw id (noise σ) := by
  have h := iIndepFun_pi (μ := fun _ : σ => gaussianReal 0 1)
    (X := fun _ => id) (fun _ => aemeasurable_id)
  exact h.hasGaussianLaw fun i => (measurePreserving_eval
    (fun _ : σ => gaussianReal 0 1) i).hasLaw.hasGaussianLaw

theorem compare_law (M : ℕ) (A : I × Fin m → Coordinate (Fin n) (Fin p)) :
    HasGaussianLaw (GaussianPath.compare M A) (noise (Source m n M)) := by
  let L (i : I) : (Source m n M → ℝ) →L[ℝ] ℝ :=
    ∑ k, row M A i k • ContinuousLinearMap.proj k
  convert noise_law.map_fun (ContinuousLinearMap.pi L) using 1
  funext z i
  simp [compare_eq,L]

omit [Fintype I] in
theorem compare_cov (M : ℕ) (A : I × Fin m → Coordinate (Fin n) (Fin p)) (i j : I) :
    cov[fun z => GaussianPath.compare M A z i,fun z => GaussianPath.compare M A z j;
      noise (Source m n M)] = ∑ r, Coordinate.comparison M (A (i,r)) (A (j,r)) := by
  simp only [compare_eq]
  rw [covariance_linear_noise]
  unfold row
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  simp only [comparisonRow_inner]
  simp

theorem comparison_range [NeZero n] {u w : ℕ} (hu : 4^u ≤ M)
    (U W : Coordinate (Fin n) (Fin p))
    (hU : (U.H^2).trace = (n:ℝ)) (hW : (W.H^2).trace = (n:ℝ))
    (hc : U.c = throughOrder (4^u)) (hd : W.c = throughOrder (4^w))
    (h : 0 ≤ Path.innerTrace U.H W.H) :
    0 ≤ Coordinate.comparison M U W ∧
      Coordinate.comparison M U W ≤ prefixMean (4^min u w) 1 := by
  have hh := le_trans (le_abs_self _) (innerTrace_range hU hW U.symm W.symm)
  have := NeZero.pos n
  have he : Path.innerTrace U.H U.H = 1 := by
    rw [Path.innerTrace, ← pow_two, hU, div_self (by positivity)]
  rw [Coordinate.comparison,hc,hd,← comparison_min (b := w) hU hu]
  unfold comparisonCov
  simp only [Fintype.card_fin]
  constructor
  · refine sum_nonneg fun k _ => ?_
    exact mul_nonneg (by unfold throughOrder; split_ifs <;> positivity) (pow_nonneg h k)
  refine sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (hh.trans_eq he.symm) k)
    (by unfold throughOrder; split_ifs <;> positivity)

theorem comparison_regular [NeZero n] (hv : ∀ i, 4^(v i) ≤ M)
    (hc : ∀ i r, (A (i,r)).c = throughOrder (4^(v i)))
    (ht : ∀ i r, ((A (i,r)).H^2).trace = (n:ℝ))
    (hp : ∀ i j r, 0 ≤ Path.innerTrace (A (i,r)).H (A (j,r)).H) :
    Regular (noise (Source m n M)) (GaussianPath.compare M A) v m := by
  refine ⟨compare_law M A,?_,?_,?_,?_⟩
  · intro i
    simp only [compare_eq]
    exact mean_linear_noise _
  · intro i
    rw [compare_cov]
    simp only [Coordinate.comparison,hc,comparison_short (ht i _) (hv i)]
    rw [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,Replicate.time_eq]
  · intro i j
    rw [compare_cov]
    exact sum_nonneg fun r _ => (comparison_range (hv i) _ _ (ht i r) (ht j r)
      (hc i r) (hc j r) (hp i j r)).1
  intro i j
  rw [compare_cov]
  refine (sum_le_sum (s := univ) fun r _ => (comparison_range (hv i) _ _
    (ht i r) (ht j r) (hc i r) (hc j r) (hp i j r)).2).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Replicate.time_eq]

end GraphClustering.ShortGaussian
end
