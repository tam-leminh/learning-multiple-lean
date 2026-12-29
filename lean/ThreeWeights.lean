module

public import ThreeGroups

/-! Diagonal weighting and the Gaussian representation of the row loadings. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Three

variable {n p : ℕ}
variable (r : Rows n) (θ ϕ : Law)


def diag (a : Fin n → ℝ) : Op n := LinearMap.toContinuousLinearMap
  { toFun := fun z => WithLp.toLp 2 fun i => a i * z i
    map_add' := by intro x y; ext i; simp [mul_add]
    map_smul' := by intro c x; ext i; simp; ring }

theorem diag_apply (a : Fin n → ℝ) (z : E n) (i : Fin n) :
    diag a z i = a i * z i := rfl

theorem diag_sym (a : Fin n → ℝ) : Probe.Sym (diag a) := by
  intro x y
  change ⟪diag a x,y⟫ = ⟪x,diag a y⟫
  simp only [PiLp.inner_apply,Real.inner_apply,diag_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem diag_tr (a : Fin n → ℝ) : tr (diag a) = ∑ i, a i := by
  change LinearMap.trace ℝ _ (diag a).toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply]
  change ⟪EuclideanSpace.single i 1,diag a (EuclideanSpace.single i 1)⟫ = _
  simp [EuclideanSpace.inner_single_left,diag_apply]

theorem diag_mul (a b : Fin n → ℝ) :
    diag a * diag b = diag (fun i => a i * b i) := by
  ext x i
  rw [mul_eval,diag_apply,diag_apply,diag_apply,mul_assoc]

theorem diag_pow (a : Fin n → ℝ) (k : ℕ) :
    (diag a)^k = diag (fun i => a i ^ k) := by
  induction k with
  | zero => ext x i; simp [diag_apply]
  | succ k ih => simp only [pow_succ,ih,diag_mul]

theorem diag_size {a : Fin n → ℝ} {b : ℝ} (hb : 0 ≤ b) (ha : ∀ i, |a i| ≤ b)
    (x : E n) : ‖diag a x‖ ≤ b * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,diag_apply,mul_pow,mul_sum]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((ha i).trans (le_abs_self b))) (sq_nonneg _)

def H := diag (fun i => θ.f (r.loc i))
def scaleRows := diag (fun i => √(θ.q (r.loc i)))
def X (z : E n) := (√n)⁻¹ • scaleRows r θ z
def U (w : E p) := (√p)⁻¹ • w

theorem trace_pair : tr (H r θ * H r ϕ) = n * dot θ.f ϕ.f := by
  rw [H,H,diag_mul,diag_tr]
  exact r.average (fun k => θ.f k * ϕ.f k)

theorem trace_normal : tr ((H r θ)^2) = n := by
  rw [sq,trace_pair,θ.normed,mul_one]

theorem fourth_bound : tr ((H r θ)^4) ≤ 16*n := by
  rw [H,diag_pow,diag_tr]
  calc
    _ ≤ ∑ _i : Fin n, (2:ℝ)^4 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (θ.range _).1 (θ.range _).2 4
    _ = _ := by simp; ring

theorem weight_size (x : E n) : ‖H r θ x‖ ≤ 2*‖x‖ :=
  diag_size (by norm_num) (fun _ => abs_le.mpr
    ⟨(by norm_num : -(2:ℝ) ≤ 0).trans (θ.range _).1,(θ.range _).2⟩) x

theorem row_law :
    (stdGaussian (E n)).map (fun z => (scaleRows r θ z).ofLp) =
      Measure.pi (fun i => gaussianReal 0 (θ.q (r.loc i)).toNNReal) := by
  let f (i : Fin n) (x : ℝ) := √(θ.q (r.loc i))*x
  have hf (i : Fin n) : Measurable (f i) := by unfold f; fun_prop
  have he (i : Fin n) : (gaussianReal 0 1).map (f i) =
      gaussianReal 0 (θ.q (r.loc i)).toNNReal := by
    unfold f
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (by simp [Real.sq_sqrt (θ.lower _),Real.coe_toNNReal _ (θ.lower _)])
  have (i : Fin n) : SigmaFinite ((gaussianReal 0 1).map (f i)) := by rw [he]; infer_instance
  have hm : Measurable (fun z => (scaleRows r θ z).ofLp) :=
    (WithLp.measurable_ofLp _ _).comp (scaleRows r θ).continuous.measurable
  rw [← map_pi_eq_stdGaussian,Measure.map_map hm (WithLp.measurable_toLp _ _)]
  exact (Measure.pi_map_pi (μ := fun _ => gaussianReal 0 1)
    (fun i => (hf i).aemeasurable)).trans (congrArg Measure.pi (funext he))

theorem scale_sq (z : E n) (i : Fin n) :
    (scaleRows r θ z i)^2 = θ.q (r.loc i)* (z i)^2 := by
  rw [scaleRows,diag_apply,mul_pow,Real.sq_sqrt (θ.lower _)]

theorem scale_cross (x : E n) :
    ‖scaleRows r ϕ x‖^2 = ∑ i, ϕ.q (r.loc i) * x i ^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,scale_sq]

theorem signal_cross (z : E n) :
    ϕ.ν * ‖scaleRows r ϕ (scaleRows r θ z)‖^2 = n * ⟪X r θ z,H r ϕ (X r θ z)⟫ := by
  by_cases hn : n = 0
  · subst n
    simp [scale_cross]
  have hn' : (0:ℝ) < n := by positivity
  rw [X,map_smul,real_inner_smul_left,real_inner_smul_right,scale_cross,PiLp.inner_apply]
  rw [← mul_assoc (√(n:ℝ))⁻¹,← sq,inv_pow,Real.sq_sqrt hn'.le,
    mul_inv_cancel_left₀ hn'.ne',mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Real.inner_apply,H,diag_apply,Law.f]
  ring

end GraphClustering.Three
end
