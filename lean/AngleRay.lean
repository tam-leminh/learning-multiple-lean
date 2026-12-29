module

public import AngleSplit
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The change of variable between a positive Gaussian coordinate and the scaled cosine. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Angular

variable {n p : ℕ}
variable {P R y x : ℝ}


def band (P : ℝ) := Set.Ioo 0 (√P)
def coordAt (P R y : ℝ) := R*y/√(P-y^2)
def yAt (P R x : ℝ) := √P*x/√(R^2+x^2)
def slopeAt (P R y : ℝ) := R*P/(√(P-y^2))^3

theorem inside (hy : y ∈ band P) : 0 < P-y^2 := by
  have hy' : y < √P := hy.2
  exact sub_pos.mpr ((Real.lt_sqrt (by linarith [hy.1])).mp hy')

theorem coord_pos (hR : 0 < R) (hy : y ∈ band P) : 0 < coordAt P R y := by
  have h := inside hy
  have := hy.1
  unfold coordAt
  positivity

theorem y_mem (hp : 0 < P) (hR : 0 < R) (hx : 0 < x) : yAt P R x ∈ band P := by
  have h : x < √(R^2+x^2) := (Real.lt_sqrt hx.le).mpr (by linarith [sq_pos_of_pos hR])
  exact ⟨by unfold yAt; positivity,(div_lt_iff₀ (by positivity)).mpr
    (mul_lt_mul_of_pos_left h (by positivity))⟩

theorem length_at (hp : 0 < P) (hR : 0 < R) (hy : y ∈ band P) :
    √(R^2 + (coordAt P R y)^2) = R*√P/√(P-y^2) := by
  have h := inside hy
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  unfold coordAt
  field_simp
  nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt h.le]

theorem y_coord (hp : 0 < P) (hR : 0 < R) (hy : y ∈ band P) :
    yAt P R (coordAt P R y) = y := by
  have h := inside hy
  rw [yAt,length_at hp hR hy,coordAt]
  field_simp

theorem coord_y (hp : 0 < P) (hR : 0 < R) (hx : 0 < x) :
    coordAt P R (yAt P R x) = x := by
  have he : P - (yAt P R x)^2 = (√P*R/√(R^2+x^2))^2 := by
    rw [yAt,div_pow,mul_pow,div_pow,mul_pow,Real.sq_sqrt hp.le,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [coordAt,he,Real.sqrt_sq (by positivity),yAt]
  field_simp

theorem coord_deriv (hR : 0 < R) (hy : y ∈ band P) :
    HasDerivAt (coordAt P R) (slopeAt P R y) y := by
  have h := inside hy
  have hn : HasDerivAt (fun x : ℝ => R*x) R y := by simpa using (hasDerivAt_id' y).const_mul R
  have hd := (((hasDerivAt_id' y).pow 2).const_sub P).sqrt h.ne'
  suffices (R*√(P-y^2) - R*y*(-(↑(2:ℕ)*y^(2-1:ℕ)*1)/(2*√(P-y^2))))/(√(P-y^2))^2 =
      slopeAt P R y from this ▸ (hn.div hd (Real.sqrt_pos.mpr h).ne')
  unfold slopeAt
  field_simp
  norm_num
  linarith [Real.sq_sqrt h.le]

theorem coord_image (hp : 0 < P) (hR : 0 < R) :
    coordAt P R '' band P = Set.Ioi 0 := by
  ext x
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact coord_pos hR hy,
    fun hx => ⟨yAt P R x,y_mem hp hR hx,coord_y hp hR hx⟩⟩

theorem coord_inj (hp : 0 < P) (hR : 0 < R) :
    Set.InjOn (coordAt P R) (band P) := by
  intro x hx y hy he
  rw [← y_coord hp hR hx,he,y_coord hp hR hy]

theorem ray_integral (hp : 0 < P) (hR : 0 < R) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ, g x) = (∫⁻ y in band P, ENNReal.ofReal |slopeAt P R y| *
      g (coordAt P R y)) + ∫⁻ y in band P, ENNReal.ofReal |slopeAt P R y| *
      g (-coordAt P R y) := by
  have hh : (fun y => -coordAt P R y) '' band P = Set.Iio 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact neg_neg_of_pos (coord_pos hR hy)
    · intro hx
      obtain ⟨y,hy,he⟩ := (show -x ∈ coordAt P R '' band P by
        rw [coord_image hp hR]; exact neg_pos.mpr (show x < 0 from hx))
      exact ⟨y,hy,by simp [he]⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := band P)
    measurableSet_Ioo (fun _ hy => (coord_deriv hR hy).hasDerivWithinAt) (coord_inj hp hR) g
  have hn := lintegral_image_eq_lintegral_abs_deriv_mul (s := band P)
    measurableSet_Ioo (fun _ hy => (coord_deriv hR hy).fun_neg.hasDerivWithinAt)
    (fun x hx y hy he => coord_inj hp hR hx hy (neg_injective he)) g
  rw [coord_image hp hR] at h
  rw [hh,Measure.restrict_congr_set Iio_ae_eq_Iic] at hn
  simp only [abs_neg] at hn
  rw [← h,← hn,← Set.compl_Ioi,lintegral_add_compl _ measurableSet_Ioi]

def rayMass (P R y : ℝ) :=
  ENNReal.ofReal |slopeAt P R y| * gaussianPDF 0 1 (coordAt P R y)

theorem mcoord {Ω : Type} [MeasurableSpace Ω] {r f : Ω → ℝ} (hr : Measurable r)
    (hf : Measurable f) (P : ℝ) : Measurable (fun z => coordAt P (r z) (f z)) := by
  unfold coordAt
  fun_prop

theorem mrayMass {Ω : Type} [MeasurableSpace Ω] {r f : Ω → ℝ} (hr : Measurable r)
    (hf : Measurable f) (P : ℝ) : Measurable (fun z => rayMass P (r z) (f z)) := by
  have hs : Measurable (fun z => slopeAt P (r z) (f z)) := by unfold slopeAt; fun_prop
  simp only [rayMass,← Real.norm_eq_abs]
  exact hs.norm.ennreal_ofReal.mul ((measurable_gaussianPDF 0 1).comp (mcoord hr hf P))

theorem ray_gaussian (hp : 0 < P) (hR : 0 < R) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂gaussianReal 0 1) =
      ∫⁻ y in band P, rayMass P R y * (g (coordAt P R y) + g (-coordAt P R y)) := by
  have he (x : ℝ) : gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
    simp [gaussianPDF_def,gaussianPDFReal_def]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF _ _) hg,ray_integral hp hR]
  simp only [Pi.mul_apply,rayMass,mul_add,← mul_assoc,he]
  rw [lintegral_add_left]
  exact (mrayMass (measurable_const (a := R)) (measurable_id (α := ℝ)) P).mul (hg.comp
    (mcoord (measurable_const (a := R)) (measurable_id (α := ℝ)) P))

end GraphClustering.Angular
end
