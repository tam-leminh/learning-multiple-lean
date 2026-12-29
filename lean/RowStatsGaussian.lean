module

public import RowStatsBase

/-! Exact mean and variance of a weighted sum of shifted Gaussian squares. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath Polynomial
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable {ι : Type} [Fintype ι]


theorem he_two (x : ℝ) : He 2 x = x ^ 2 - 1 := by
  change aeval x (hermite (1 + 1)) = _
  rw [hermite_succ, hermite_one, derivative_X, map_sub, map_mul, aeval_X, map_one, sq]

theorem he_lp (m : ℝ) : MemLp (fun x => He 2 (x+m)) 2 (gaussianReal 0 1) := by
  have h := integrable_He_shift 2 m
  apply (memLp_two_iff_integrable_sq h.1).mpr
  simpa only [sq] using integrable_He_mul_He_shift 2 2 m m

theorem he_var (m : ℝ) :
    variance (fun x => He 2 (x+m)) (gaussianReal 0 1) = 2 + 4*m^2 := by
  rw [variance_eq_sub (he_lp m), integral_He_shift]
  simp only [Pi.pow_apply, sq]
  rw [integral_He_mul_He_shift]
  norm_num [Finset.sum_range_succ,Nat.choose,Nat.descFactorial]
  ring

def centered (w a : ι → ℝ) (Z : ι → ℝ) := ∑ i, w i * ((Z i + a i)^2 - 1)

theorem centered_bound (w a : ι → ℝ) : Bound (noise ι) (centered w a)
    (∑ i, w i * (a i)^2)
    ((∑ i, (w i)^2 * (2 + 4 * (a i)^2)) + (∑ i, w i * (a i)^2)^2) := by
  let X := fun i (x : ℝ) => w i * He 2 (x+a i)
  let μ := fun _ : ι => gaussianReal 0 1
  have hl (i : ι) : MemLp (X i) 2 (μ i) := (he_lp (a i)).const_mul _
  have hx : centered w a = ∑ i, fun z : ι → ℝ => X i (z i) := by
    ext z
    simp [centered,X,he_two]
  have hm (i : ι) : MemLp (fun z => X i (z i)) 2 (Measure.pi μ) :=
    (hl i).comp_measurePreserving (measurePreserving_eval μ i)
  rw [hx]
  have hs : MemLp (∑ i, fun z : ι → ℝ => X i (z i)) 2 (Measure.pi μ) :=
    memLp_finsetSum' _ fun i _ => hm i
  have hav : (∫ z, (∑ i, fun y : ι → ℝ => X i (y i)) z ∂Measure.pi μ) = ∑ i, w i * a i^2 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hm i).integrable (by norm_num))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_comp_eval (μ := μ) (i := i) (hl i).aestronglyMeasurable]
    exact (integral_const_mul _ _).trans (congrArg (w i * ·) (integral_He_shift 2 _))
  refine ⟨hs,hav,?_⟩
  have hv := variance_sum_pi (μ := μ) (X := X) hl
  rw [variance_eq_sub hs,hav] at hv
  have hh (i : ι) : variance (X i) (μ i) = w i^2 * (2 + 4*(a i)^2) := by
    unfold X μ
    rw [variance_const_mul,he_var]
  simp only [hh,Pi.pow_apply] at hv
  exact (sub_eq_iff_eq_add.mp hv).le

def excess (w : ι → ℝ) (Y : EuclideanSpace ℝ ι) := ∑ i, w i * ((Y i)^2 - 1)

theorem measurable_excess (w : ι → ℝ) : Measurable (excess w) := by
  unfold excess
  fun_prop

theorem excess_bound (w : ι → ℝ) (a : EuclideanSpace ℝ ι) :
    Bound (stdGaussian (EuclideanSpace ℝ ι)) (fun Z => excess w (Z+a))
      (∑ i, w i * (a i)^2)
      ((∑ i, (w i)^2 * (2 + 4 * (a i)^2)) + (∑ i, w i * (a i)^2)^2) := by
  have hp : MeasurePreserving (WithLp.toLp 2) (noise ι) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨WithLp.measurable_toLp _ _,map_pi_eq_stdGaussian⟩
  exact Bound.move (G := WithLp.toLp 2) (Y := fun Z => excess w (Z+a))
    (centered_bound w a.ofLp) hp ((measurable_excess w).comp (measurable_id.add_const _))

def lengthSq (w : Probe.E p) := ∑ i, (w i)^2

theorem length_bound (p : ℕ) : Bound (stdGaussian (Probe.E p)) lengthSq p (p*2+(p:ℝ)^2) := by
  have hb : Bound (stdGaussian (Probe.E p)) (excess (fun _ : Fin p => 1)) 0 (p*2) := by
    simpa using excess_bound (fun _ : Fin p => 1) 0
  have hh : lengthSq (p := p) = fun w => excess (fun _ => 1) w + p := by
    funext w
    simp [lengthSq,excess,Finset.sum_sub_distrib]
  rw [hh]
  have h : MemLp (fun w => excess (fun _ => 1) w + (p:ℝ)) 2 (stdGaussian (Probe.E p)) :=
    hb.lp.add (memLp_const (p:ℝ))
  have he : (∫ w, excess (fun _ : Fin p => 1) w + p ∂stdGaussian (Probe.E p)) = p := by
    rw [integral_add (hb.lp.integrable (by norm_num)) (integrable_const _),hb.avg]
    simp
  refine ⟨h,he,?_⟩
  have hv := variance_add_const hb.lp.aestronglyMeasurable (p:ℝ)
  rw [variance_eq_sub h,variance_eq_sub hb.lp,hb.avg,he] at hv
  simp only [Pi.pow_apply] at hv
  linarith [hb.moment]

end GraphClustering.RowStats
end
