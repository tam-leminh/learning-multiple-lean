module

public import LoadInflatedSigns
public import ProbeTilt

/-! Integration of the Gaussian auxiliary variable retains the mixed term through the factor r / (1-rA). -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.LoadingPath

open PairCount

variable {n p : ℕ} {u r A ν β x y : ℝ}

def mix (r A u K : ℝ) := second u + r/(1-r*A)*(K*first u)^2

def linear (n : ℕ) (r u K β : ℝ) :=
  √(r/n) * (K*n) * |β| * first u

theorem exponent_bound {a : Fin n → ℝ} {K : ℝ} (hn : 0 < n) (hr : 0 < r)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i ≤ K*n) (ha₂ : ∑ i, a i^2 ≤ A*n)
    (u β h : ℝ) :
    (∑ i, ((√(r/n) * a i * h)^2/2 + |√(r/n) * a i * h| * |β| * first u +
      β^2 * second u/2)) ≤ r*A/2*h^2 + linear n r u K β * |h| + n*β^2*second u/2 := by
  have hp : (0:ℝ) < n := by positivity
  have hf : 0 ≤ first u := sq_nonneg _
  have he (i : Fin n) :
      (√(r/n) * a i * h)^2/2 + |√(r/n) * a i * h| * |β| * first u =
        (r/n*h^2/2) * a i^2 + (√(r/n)*|h| * |β| * first u) * a i := by
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),abs_mul,abs_mul,abs_of_nonneg (ha i),
      abs_of_nonneg (sqrt_nonneg _)]
    ring
  simp only [he,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left ha₂ (by positivity : 0 ≤ r/n*h^2/2))
    (mul_le_mul_of_nonneg_left ha₁
      (by positivity : 0 ≤ √(r/n)*|h| * |β| * first u))) _).trans_eq ?_
  unfold linear
  field_simp

theorem linear_sq (hn : 0 < n) (hr : 0 < r) (u K β : ℝ) :
    linear n r u K β ^ 2 = r * n * β^2 * (K * first u)^2 := by
  unfold linear
  simp only [mul_pow,sq_abs,sq_sqrt (by positivity : 0 ≤ r/n)]
  field_simp

def normFactor (q : ℝ) := exp (-log (1-q)/2)

theorem normFactor_pos (q : ℝ) : 0 < normFactor q := exp_pos _

theorem gaussian_eval {q : ℝ} (hq : q < 1) (b c : ℝ) :
    (∫ h : ℝ, exp (q/2*h^2 + b*h + c) ∂gaussianReal 0 1) =
      normFactor q * exp ((1-q)⁻¹ * b^2/2 + c) := by
  have he (h : ℝ) : q/2*h^2 + b*h + c = q/2*(h^2-1)+b*h + (q/2+c) := by ring
  simp_rw [he, exp_add _ (q/2+c)]
  rw [integral_mul_const,Probe.tilt_exact _ _ (by linarith),
    show 1-2*(q/2) = 1-q by ring,normFactor,← exp_add,← exp_add]
  congr 1
  ring

theorem gaussian_int {q : ℝ} (hq : q < 1) (b c : ℝ) :
    Integrable (fun h : ℝ => exp (q/2*h^2 + b*h + c)) (gaussianReal 0 1) := by
  by_contra hg
  exact (mul_pos (normFactor_pos _) (exp_pos _)).ne'
    ((gaussian_eval hq b c).symm.trans (integral_undef hg))

theorem linearized_integral (a : Fin n → ℝ) (hr : 0 < r) (u β : ℝ) :
    Integrable (linearized a r u β) (gaussianReal 0 1) ∧
    (∫ h, linearized a r u β h ∂gaussianReal 0 1) = signKernel a r u β := by
  let d (z : Fin n → Bool) := √(r/n) * (∑ i, a i * bit (z i))
  let f (z : Fin n → Bool) (h : ℝ) :=
    ((1/2 : ℝ)^n) * exp (d z * h) * ∏ i, kernel u β (z i)
  have h (z : Fin n → Bool) (_ : z ∈ univ) : Integrable (f z) (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal (d z)).const_mul _).mul_const _
  refine ⟨integrable_finsetSum _ h, (integral_finsetSum univ h).trans ?_⟩
  refine sum_congr rfl fun z _ => ?_
  have he : (∫ x : ℝ, exp (d z * x) ∂gaussianReal 0 1) = exp ((d z)^2/2) := by
    simpa only [mgf,id_eq,zero_mul,zero_add,NNReal.coe_one,one_mul] using
      congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (d z)
  have he' : exp ((d z)^2/2) = tilt a r z := by
    unfold d tilt
    rw [mul_pow,sq_sqrt (by positivity)]
    congr 1
    ring
  unfold f
  rw [integral_mul_const,integral_const_mul,he,he']
  rfl

theorem sign_bound {a : Fin n → ℝ} {K : ℝ} (hn : 0 < n) (hr : 0 < r) (hrA : r*A < 1)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i ≤ K*n) (ha₂ : ∑ i, a i^2 ≤ A*n)
    (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (β : ℝ) :
    signKernel a r u β ≤ 2 * normFactor (r*A) * exp (mix r A u K * (n*β^2)/2) := by
  let b := linear n r u K β
  let c := (n:ℝ)*β^2*second u/2
  obtain ⟨hi,he⟩ := linearized_integral a hr u β
  have h (x : ℝ) : linearized a r u β x ≤
      exp (r*A/2*x^2 + b*x + c) + exp (r*A/2*x^2 + -b*x + c) := by
    refine (linearized_upper a r β x hu hu').trans
      ((exp_le_exp.mpr (exponent_bound hn hr ha ha₁ ha₂ u β x)).trans ?_)
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hx,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  rw [← he]
  refine (integral_mono hi ((gaussian_int hrA b c).add (gaussian_int hrA (-b) c)) h).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (gaussian_int hrA b c) (gaussian_int hrA (-b) c),
    gaussian_eval hrA,gaussian_eval hrA,neg_sq,← two_mul,← mul_assoc]
  congr 2
  unfold mix b c
  rw [linear_sq hn hr]
  ring

end GraphClustering.LoadingPath
end
