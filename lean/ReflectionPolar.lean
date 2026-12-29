module

public import ReflectionFolded
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! The angle in the positive quadrant has constant density. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


theorem radial_density (r u : ℝ) :
    density (r*cos u,r*sin u) = density (r,0) := by
  simp only [density,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (√(2 * π))⁻¹ _ (√(2 * π))⁻¹,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  nlinarith [congrArg (fun v => r^2 * v) (sin_sq_add_cos_sq u)]

theorem in_quadrant {r u : ℝ} (hr : 0 < r) (hu : u ∈ Set.Ioo (-π) π) :
    (r*cos u,r*sin u) ∈ quadrant ↔ u ∈ Set.Ioo 0 (π/2) := by
  change 0 < r*cos u ∧ 0 < r*sin u ↔ 0 < u ∧ u < π/2
  rw [mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left hr]
  constructor
  · rintro ⟨hc,hs⟩
    refine ⟨lt_of_not_ge fun hn => hs.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le hn hu.1.le),
      lt_of_not_ge fun hn => hc.not_ge (cos_nonpos_of_pi_div_two_le_of_le hn ?_)⟩
    linarith [hu.2,Real.pi_pos]
  · rintro ⟨hl,hh⟩
    exact ⟨cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hh⟩,sin_pos_of_pos_of_lt_pi hl hu.2⟩

def radial (r : ℝ) := ENNReal.ofReal r * density (r,0)

theorem measurable_radial : Measurable radial := by
  unfold radial density
  fun_prop

variable {A : Set (ℝ × ℝ)} {θ : ℝ}


def Sector (A : Set (ℝ × ℝ)) (θ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ u ∈ Set.Ioo 0 (π/2), (r*cos u,r*sin u) ∈ A ↔ u < θ

theorem sector_apply (hA : Sector A θ) (ht : θ ≤ π/2) {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    ENNReal.ofReal p.1 • (A ∩ quadrant).indicator density (polarCoord.symm p) =
      radial p.1 * (Set.Ioo 0 θ).indicator (1 : ℝ → ℝ≥0∞) p.2 := by
  rw [polarCoord_target] at hp
  have hr : 0 < p.1 := hp.1
  have he : (p.1*cos p.2,p.1*sin p.2) ∈ A ∩ quadrant ↔ p.2 ∈ Set.Ioo 0 θ := by
    rw [Set.mem_inter_iff,in_quadrant hr hp.2]
    constructor
    · rintro ⟨ha,h⟩
      exact ⟨h.1,(hA p.1 hr p.2 h).mp ha⟩
    · intro h
      have hu : p.2 ∈ Set.Ioo 0 (π/2) := ⟨h.1,h.2.trans_le ht⟩
      exact ⟨(hA p.1 hr p.2 hu).mpr h.2,hu⟩
  rw [polarCoord_symm_apply]
  by_cases h : p.2 ∈ Set.Ioo 0 θ
  · rw [Set.indicator_of_mem (he.mpr h),Set.indicator_of_mem h,Pi.one_apply,mul_one,
      smul_eq_mul,radial_density]
    rfl
  rw [Set.indicator_of_notMem (mt he.mp h),Set.indicator_of_notMem h,smul_zero,mul_zero]

def constant := 4 * ∫⁻ r in Set.Ioi 0, radial r

theorem angle_integral (ht : θ ≤ π/2) :
    (∫⁻ p in polarCoord.target, radial p.1 *
      (Set.Ioo 0 θ).indicator (1 : ℝ → ℝ≥0∞) p.2) =
      (∫⁻ r in Set.Ioi 0, radial r) * ENNReal.ofReal θ := by
  have hs : Set.Ioo 0 θ ⊆ Set.Ioo (-π) π := by
    intro u hu
    exact ⟨(neg_neg_of_pos Real.pi_pos).trans hu.1,
      hu.2.trans (by linarith [Real.pi_pos])⟩
  rw [polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict]
  rw [lintegral_prod_mul (f := radial) (g := (Set.Ioo 0 θ).indicator (1 : ℝ → ℝ≥0∞))
    measurable_radial.aemeasurable (measurable_one.indicator measurableSet_Ioo).aemeasurable]
  rw [lintegral_indicator_one measurableSet_Ioo,Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left hs,Real.volume_Ioo,sub_zero]

theorem sector_mass (ha : MeasurableSet A) (hA : Sector A θ) (ht : θ ≤ π/2) :
    ((folded 1).prod (folded 1)) A = constant * ENNReal.ofReal θ := by
  rw [folded_plane ha,← lintegral_comp_polarCoord_symm,
    setLIntegral_congr_fun (μ := volume) polarCoord.open_target.measurableSet
      (f := fun p => ENNReal.ofReal p.1 • (A ∩ quadrant).indicator density (polarCoord.symm p))
      (g := fun p => radial p.1 * (Set.Ioo 0 θ).indicator (1 : ℝ → ℝ≥0∞) p.2)
      (fun _ hp => sector_apply hA ht hp)]
  rw [angle_integral ht,← mul_assoc]
  rfl

theorem sector_probability (ha : MeasurableSet A) (hA : Sector A θ)
    (h0 : 0 ≤ θ) (ht : θ ≤ π/2) :
    ((folded 1).prod (folded 1)).real A = (2/π) * θ := by
  have h : Sector Set.univ (π/2) := fun _ _ _ hu => iff_of_true (Set.mem_univ _) hu.2
  have e := congrArg ENNReal.toReal (sector_mass MeasurableSet.univ h le_rfl)
  rw [measure_univ,ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (by positivity)] at e
  have hc : constant.toReal = 2/π := by
    rw [eq_div_iff Real.pi_pos.ne']
    linarith
  rw [measureReal_def,sector_mass ha hA ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal h0,hc]

end GraphClustering.Reflection
end
