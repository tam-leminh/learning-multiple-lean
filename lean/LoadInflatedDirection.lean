module

public import LoadInflatedQuadratic
public import AngleMean
public import AngleSplit

/-! With the first direction fixed, the other direction enters only through one Gaussian projection. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.LoadingPath

open PairCount

variable {n p : ℕ} {u r A ν β x y : ℝ}

theorem coeff_dot (hn : 0 < n) (hp : 0 < p) (hv : 0 < ν) (w v : Probe.E p) :
    n * Angular.coeff n ν ν w v ^ 2 = ν^2 / p * ⟪w,v⟫^2 := by
  have h := Angular.coeff_sq w v hv.le hv.le hn
  simp only [norm_smul, Real.norm_eq_abs,mul_pow,sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg p)] at h
  refine h.trans ?_
  calc
    _ = ν^2 / (p:ℝ)^2 * (‖w‖^2 * ‖v‖^2 * Angular.scaled w v ^ 2) := by ring
    _ = _ := by rw [Angular.cosine_id]; field_simp

theorem dot_unit (hp : 0 < p) (w : Probe.E p) :
    ∃ z : Probe.E p, ‖z‖ = 1 ∧ ∀ v : Probe.E p, ⟪w,v⟫^2 = ‖w‖^2 * ⟪z,v⟫^2 := by
  by_cases hw : w = 0
  · refine ⟨EuclideanSpace.single ⟨0,hp⟩ 1,?_,?_⟩
    · simp [EuclideanSpace.single,PiLp.norm_single]
    intro v
    simp [hw]
  have h0 := norm_ne_zero_iff.mpr hw
  refine ⟨‖w‖⁻¹ • w,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ h0]
  intro v
  rw [real_inner_smul_left]
  field_simp

theorem integral_unit {z : Probe.E p} (hz : ‖z‖ = 1) {q : ℝ} (hq : q < 1) :
    (∫ v, exp (q/2*⟪z,v⟫^2) ∂stdGaussian (Probe.E p)) = normFactor q := by
  have hi : Measurable (fun v : Probe.E p => ⟪z,v⟫) := by fun_prop
  have hf : Measurable (fun x : ℝ => exp (q/2*x^2)) := by fun_prop
  have h := integral_map (μ := stdGaussian (Probe.E p)) hi.aemeasurable hf.aestronglyMeasurable
  rw [Angular.coordinate_law hz] at h
  exact h.symm.trans (by simpa using gaussian_eval hq 0 0)

theorem integrable_unit {z : Probe.E p} (hz : ‖z‖ = 1) {q : ℝ} (hq : q < 1) :
    Integrable (fun v => exp (q/2*⟪z,v⟫^2)) (stdGaussian (Probe.E p)) := by
  by_contra h
  exact (normFactor_pos _).ne' ((integral_unit hz hq).symm.trans (integral_undef h))

def strength (r ν A u K : ℝ) := ν^2 * mix r A u K * K

theorem mix_nonneg (hr : 0 < r) (hrA : r*A < 1) (u K : ℝ) :
    0 ≤ mix r A u K := by
  have h : 0 < 1-r*A := sub_pos.mpr hrA
  unfold mix second
  positivity

theorem sign_dominated {a : Fin n → ℝ} {K : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hr : 0 < r) (hv : 0 < ν) (hrA : r*A < 1)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i ≤ K*n) (ha₂ : ∑ i, a i^2 ≤ A*n)
    (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) {w z : Probe.E p}
    (hw : ‖w‖^2 ≤ K*p) (hz : ∀ v : Probe.E p, ⟪w,v⟫^2 = ‖w‖^2 * ⟪z,v⟫^2) (v : Probe.E p) :
    signKernel a r u (Angular.coeff n ν ν w v) ≤
      2 * normFactor (r*A) * exp (strength r ν A u K/2 * ⟪z,v⟫^2) := by
  refine (sign_bound hn hr hrA ha ha₁ ha₂ hu hu' _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (normFactor_pos _).le)
  rw [exp_le_exp, coeff_dot hn hp hv, hz]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
      (by positivity)) (mix_nonneg hr hrA u K)) (by norm_num)).trans_eq ?_
  unfold strength
  field_simp

theorem sign_continuous (a : Fin n → ℝ) (r u ν : ℝ) (w : Probe.E p) :
    Continuous (fun v => signKernel a r u (Angular.coeff n ν ν w v)) := by
  unfold signKernel Angular.coeff
  fun_prop

theorem average_sign {a : Fin n → ℝ} {K : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hr : 0 < r) (hv : 0 < ν) (hrA : r*A < 1)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i ≤ K*n) (ha₂ : ∑ i, a i^2 ≤ A*n)
    (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) {w : Probe.E p}
    (hw : ‖w‖^2 ≤ K*p) (hq : strength r ν A u K < 1) :
    Integrable (fun v => signKernel a r u (Angular.coeff n ν ν w v)) (stdGaussian (Probe.E p)) ∧
    (∫ v, signKernel a r u (Angular.coeff n ν ν w v) ∂stdGaussian (Probe.E p)) ≤
      2 * normFactor (r*A) * normFactor (strength r ν A u K) := by
  obtain ⟨z,hz,he⟩ := dot_unit hp w
  have h := sign_dominated hn hp hr hv hrA ha ha₁ ha₂ hu hu' hw he
  have hi := (integrable_unit hz hq).const_mul (2 * normFactor (r*A))
  have hs : Integrable (fun v => signKernel a r u (Angular.coeff n ν ν w v))
      (stdGaussian (Probe.E p)) := by
    refine hi.mono' (sign_continuous a r u ν w).measurable.aestronglyMeasurable ?_
    refine Eventually.of_forall fun v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (signKernel_nonneg a r hu hu' _)]
    exact h v
  refine ⟨hs,(integral_mono hs hi h).trans_eq ?_⟩
  rw [integral_const_mul,integral_unit hz hq]

end GraphClustering.LoadingPath
end
