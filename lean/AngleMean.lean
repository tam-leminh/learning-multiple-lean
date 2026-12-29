module

public import GaussianShift

/-! The rank-one mean and the coefficient of the latent inner product. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Angular

variable {n p : ℕ}
variable {a b : ℝ} (w v : E p)


abbrev Data (n p : ℕ) := V (Fin n × Fin p)
def feature (a : ℝ) (x : E n) (w : E p) : Data n p :=
  √(√((n:ℝ)*p)*a) • outer ((√n)⁻¹ • x) ((√p)⁻¹ • w)

def coeff (n : ℕ) (a b : ℝ) (w v : E p) :=
  √(√((n:ℝ)*p)*a) * √(√((n:ℝ)*p)*b) *
    ⟪(√p)⁻¹ • w,(√p)⁻¹ • v⟫ / n

theorem mfeature {Ω : Type} [MeasurableSpace Ω] {x : Ω → E n} {t : Ω → E p}
    (hx : Measurable x) (ht : Measurable t) (a : ℝ) :
    Measurable (fun u => feature a (x u) (t u)) :=
  (outer_continuous.measurable.comp
    ((hx.const_smul (√n)⁻¹).prodMk (ht.const_smul (√p)⁻¹))).const_smul (√(√((n:ℝ)*p)*a))

theorem pair_feature (a b : ℝ) (x z : E n) :
    ⟪feature a x w,feature b z v⟫ = coeff n a b w v * ⟪x,z⟫ := by
  simp only [feature,real_inner_smul_left,real_inner_smul_right,outer_pair,coeff]
  rw [show (√n)⁻¹ * ((√n)⁻¹ * ⟪x,z⟫) = (n:ℝ)⁻¹ * ⟪x,z⟫ by
    rw [← mul_assoc,← sq,inv_pow,Real.sq_sqrt (by positivity)]]
  ring

theorem cosine_id :
    ‖w‖^2 * ‖v‖^2 * (scaled w v)^2 = p * ⟪w,v⟫^2 := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases hv : v = 0
  · simp [hv]
  have hw' := norm_ne_zero_iff.mpr hw
  have hv' := norm_ne_zero_iff.mpr hv
  rw [scaled,mul_pow,sq_abs,Real.sq_sqrt (by positivity),cosine,div_pow]
  field_simp

theorem coeff_sq (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) :
    n * coeff n a b w v ^ 2 =
      a*b * ‖(√p)⁻¹ • w‖^2 * ‖(√p)⁻¹ • v‖^2 * scaled w v ^ 2 := by
  have hn' : (0:ℝ) < n := by positivity
  have hu (x : E p) : ‖(√p)⁻¹ • x‖^2 = ‖x‖^2/p := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [hu,hu]
  simp only [coeff,real_inner_smul_left,real_inner_smul_right,div_pow,mul_pow,
    inv_pow,Real.sq_sqrt (by positivity : 0 ≤ (p:ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ √((n:ℝ)*p)*a),
    Real.sq_sqrt (by positivity : 0 ≤ √((n:ℝ)*p)*b)]
  calc
    _ = a*b / (p:ℝ)^2 * (p * ⟪w,v⟫^2) := by
      rw [mul_mul_mul_comm (√((n:ℝ)*p)) a (√((n:ℝ)*p)) b,← sq,Real.sq_sqrt (by positivity)]
      field_simp
    _ = _ := by rw [← cosine_id]; ring

end GraphClustering.Angular
end
