module

public import CycleInterpolationBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Appendix P, Lean Lemma 22(iii), Step 5. Interpolate between independent
vectors via sin(t) X + cos(t) G. The angular parameter keeps the derivative
integrable even at the endpoints. The two Stein identities cancel the matching
covariance terms, with no inverse covariance or density assumption. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology
namespace GraphClustering.Cycle

variable {Ω Λ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → ι → ℝ} {G : Λ → ι → ℝ} {Γ : ι → ι → Ω → ℝ}
  {φ : (ι → ℝ) → ℝ} {L B : ℝ}


private theorem coord_smooth (hφ : ContDiff ℝ 2 φ) (i : ι) :
    ContDiff ℝ 1 (coordDeriv i φ) := by
  exact (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem coord_affine {ψ : (ι → ℝ) → ℝ} (hp : ContDiff ℝ 1 ψ)
    (a : ℝ) (y : ι → ℝ) (j : ι) (x : ι → ℝ) :
    coordDeriv j (fun z => ψ (a • z + y)) x = a * coordDeriv j ψ (a • x + y) := by
  have hg : HasFDerivAt (fun z => a • z + y)
      (a • ContinuousLinearMap.id ℝ (ι → ℝ)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul a).add_const y
  have hd := (hp.differentiable_one (a • x + y)).hasFDerivAt.comp x hg
  unfold coordDeriv
  rw [show (fun z => ψ (a • z + y)) = ψ ∘ (fun z => a • z + y) from rfl, hd.fderiv]
  simp

omit [IsProbabilityMeasure μ] in
private theorem stein_affine (hs : SteinIdentity μ X Γ) (i : ι)
    {ψ : (ι → ℝ) → ℝ} (hp : ContDiff ℝ 1 ψ)
    (hL : ∀ x, |ψ x| ≤ L) (hB : ∀ j x, |coordDeriv j ψ x| ≤ B)
    (a : ℝ) (y : ι → ℝ) :
    (∫ ω, X ω i * ψ (a • X ω + y) ∂μ) =
      a * ∑ j, ∫ ω, Γ i j ω * coordDeriv j ψ (a • X ω + y) ∂μ := by
  have hf : ContDiff ℝ 1 (fun z => ψ (a • z + y)) := hp.comp (by fun_prop)
  have hb (j : ι) (x : ι → ℝ) :
      |coordDeriv j (fun z => ψ (a • z + y)) x| ≤ |a| * B := by
    rw [coord_affine hp, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _ _) (abs_nonneg _)
  refine (hs i _ hf ⟨L, fun _ => hL _⟩ ⟨_, hb⟩).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [coord_affine hp, mul_left_comm]

section Product

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
private theorem int_bdd_mix {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (hX : Measurable X) (hG : Measurable G) (hψ : Continuous φ) (hL : ∀ x, |φ x| ≤ L)
    (a b : ℝ) :
    Integrable (fun z : Ω × Λ => Z z.1 * φ (a • X z.1 + b • G z.2)) (μ.prod ν) :=
  (hZ.comp_fst ν).mul_bdd ((hψ.measurable.comp (by fun_prop)).aestronglyMeasurable)
    (c := L) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hL _)

private theorem stein_product (hX : Measurable X) (hG : Measurable G)
    (hiX : ∀ i, Integrable (fun ω => X ω i) μ) (hiΓ : ∀ i j, Integrable (Γ i j) μ)
    (hs : SteinIdentity μ X Γ) (i : ι) {ψ : (ι → ℝ) → ℝ} (hp : ContDiff ℝ 1 ψ)
    (hL : ∀ x, |ψ x| ≤ L) (hB : ∀ j x, |coordDeriv j ψ x| ≤ B)
    (a b : ℝ) :
    (∫ z, X z.1 i * ψ (a • X z.1 + b • G z.2) ∂μ.prod ν) =
      a * ∑ j, ∫ z, Γ i j z.1 * coordDeriv j ψ (a • X z.1 + b • G z.2) ∂μ.prod ν := by
  have hder (j : ι) : Continuous (coordDeriv j ψ) :=
    ((hp.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hi (j : ι) := int_bdd_mix (ν := ν) (hiΓ i j) hX hG (hder j) (hB j) a b
  rw [integral_prod_symm _ (int_bdd_mix (hiX i) hX hG hp.continuous hL a b)]
  simp_rw [stein_affine hs i hp hL hB]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hi j).integral_prod_right)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (integral_prod_symm _ (hi j)).symm

end Product

private theorem deriv_expand (φ : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ φ x v = ∑ i, v i * coordDeriv i φ x := by
  have hv : ∑ i, (v i) • (Pi.single i 1 : ι → ℝ) = v := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, coordDeriv]

private def blend (X : Ω → ι → ℝ) (G : Λ → ι → ℝ) (t : ℝ) (z : Ω × Λ) : ι → ℝ :=
  sin t • X z.1 + cos t • G z.2

private def slope (X : Ω → ι → ℝ) (G : Λ → ι → ℝ) (φ : (ι → ℝ) → ℝ)
    (t : ℝ) (z : Ω × Λ) : ℝ :=
  ∑ i, (cos t * X z.1 i - sin t * G z.2 i) * coordDeriv i φ (blend X G t z)

omit [MeasurableSpace Ω] [MeasurableSpace Λ] in
private theorem mix_deriv (hφ : ContDiff ℝ 2 φ) (z : Ω × Λ) (t : ℝ) :
    HasDerivAt (fun u => φ (blend X G u z)) (slope X G φ t z) t := by
  have hd : HasDerivAt (fun u => blend X G u z) (cos t • X z.1 + (-sin t) • G z.2) t :=
    ((Real.hasDerivAt_sin t).smul_const (X z.1)).add
      ((Real.hasDerivAt_cos t).smul_const (G z.2))
  have hh := ((hφ.differentiable (by norm_num) (blend X G t z)).hasFDerivAt).comp_hasDerivAt t hd
  rw [deriv_expand] at hh
  simpa only [Function.comp_def, slope, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
    sub_eq_add_neg] using hh

private theorem mean_deriv (hX : Measurable X) (hG : Measurable G)
    (hiX : ∀ i, Integrable (fun ω => X ω i) μ) (hiG : ∀ i, Integrable (fun ω => G ω i) ν)
    (hφ : ContDiff ℝ 2 φ) (ht : ∀ x, |φ x| ≤ 1)
    (hL : ∀ i x, |coordDeriv i φ x| ≤ L) (t : ℝ) :
    HasDerivAt (fun u => ∫ z, φ (blend X G u z) ∂μ.prod ν)
      (∫ z, slope X G φ t z ∂μ.prod ν) t := by
  let major (z : Ω × Λ) := ∑ i, (|X z.1 i| + |G z.2 i|) * L
  have hm : Integrable major (μ.prod ν) := by
    exact integrable_finsetSum _ fun i _ =>
      (((hiX i).abs.comp_fst ν).add ((hiG i).abs.comp_snd μ)).mul_const _
  have hb (u : ℝ) : Measurable (blend X G u) := by unfold blend; fun_prop
  have hi (u : ℝ) : AEStronglyMeasurable (fun z => φ (blend X G u z)) (μ.prod ν) :=
    (hφ.continuous.measurable.comp (hb u)).aestronglyMeasurable
  have hi' : Integrable (fun z => φ (blend X G t z)) (μ.prod ν) :=
    (integrable_const (1:ℝ)).mono' (hi t) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact ht _)
  have hs : Measurable (slope X G φ t) := by
    unfold slope
    apply Finset.measurable_sum
    intro i _
    exact Measurable.mul (by fun_prop) ((coord_smooth hφ i).continuous.measurable.comp (hb t))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u z => φ (blend X G u z)) (F' := slope X G φ) Filter.univ_mem
    (Eventually.of_forall hi) hi' hs.aestronglyMeasurable ?_ hm
    (ae_of_all _ fun z u _ => mix_deriv hφ z u)).2
  filter_upwards with z
  intro u _
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul ?_ (hL i _) (abs_nonneg _) (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))

variable {S : ι → ι → ℝ} {A : ℝ}

private theorem stein_product_right (hX : Measurable X) (hG : Measurable G)
    (hiG : ∀ i, Integrable (fun ω => G ω i) ν)
    (hg : SteinIdentity ν G (fun i j _ => S i j)) (i : ι)
    {ψ : (ι → ℝ) → ℝ} (hp : ContDiff ℝ 1 ψ)
    (hL : ∀ x, |ψ x| ≤ L) (hB : ∀ j x, |coordDeriv j ψ x| ≤ B)
    (a b : ℝ) :
    (∫ z, G z.2 i * ψ (a • X z.1 + b • G z.2) ∂μ.prod ν) =
      b * ∑ j, ∫ z, S i j * coordDeriv j ψ (a • X z.1 + b • G z.2) ∂μ.prod ν := by
  rw [← integral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, add_comm (a • _)]
  rw [stein_product hG hX hiG (fun _ _ => integrable_const _) hg i hp hL hB b a]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_prod_swap (μ := μ) (ν := ν)]
  simp only [Prod.fst_swap, Prod.snd_swap]

omit [DecidableEq ι] in
private theorem pair_error (hX : Measurable X) (hG : Measurable G)
    {Z : Ω → ℝ} {c : ℝ} (hi : Integrable Z μ) (he : (∫ ω, |Z ω - c| ∂μ) ≤ A)
    {ψ : (ι → ℝ) → ℝ} (hp : Continuous ψ) (hB : 0 ≤ B) (hb : ∀ x, |ψ x| ≤ B)
    (a b : ℝ) :
    |(∫ z, Z z.1 * ψ (a • X z.1 + b • G z.2) ∂μ.prod ν) -
      ∫ z, c * ψ (a • X z.1 + b • G z.2) ∂μ.prod ν| ≤ A * B := by
  rw [← integral_sub (int_bdd_mix hi hX hG hp hb a b)
    (int_bdd_mix (integrable_const c) hX hG hp hb a b), ← Real.norm_eq_abs]
  have hi' : Integrable (fun z : Ω × Λ => |Z z.1 - c|) (μ.prod ν) :=
    ((hi.sub (integrable_const c)).abs.comp_fst ν)
  refine (norm_integral_le_of_norm_le (hi'.mul_const B) ?_).trans ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  · rw [integral_mul_const, integral_prod _ hi']
    simpa using mul_le_mul_of_nonneg_right he hB

private theorem slope_bound (hX : Measurable X) (hG : Measurable G)
    (hiX : ∀ i, Integrable (fun ω => X ω i) μ) (hiG : ∀ i, Integrable (fun ω => G ω i) ν)
    (hiΓ : ∀ i j, Integrable (Γ i j) μ)
    (hs : SteinIdentity μ X Γ) (hg : SteinIdentity ν G (fun i j _ => S i j))
    (he : ∀ i j, (∫ ω, |Γ i j ω - S i j| ∂μ) ≤ A)
    (hφ : ContDiff ℝ 2 φ) (hL : ∀ i x, |coordDeriv i φ x| ≤ L)
    (hB : 0 ≤ B) (hb : ∀ i j x, |coordDeriv j (coordDeriv i φ) x| ≤ B)
    (t : ℝ) (ht : t ∈ Set.Icc 0 (π / 2)) :
    |∫ z, slope X G φ t z ∂μ.prod ν| ≤
      sin t * cos t * (A * (Fintype.card ι : ℝ) ^ 2 * B) := by
  have ht0 : 0 ≤ sin t * cos t :=
    mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
      (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
  have hx (i : ι) : Integrable (fun z => X z.1 i * coordDeriv i φ (blend X G t z)) (μ.prod ν) :=
    int_bdd_mix (ν := ν) (hiX i) hX hG
      (coord_smooth hφ i).continuous (hL i) (sin t) (cos t)
  have hm : Measurable (blend X G t) := by unfold blend; fun_prop
  have hy (i : ι) : Integrable (fun z => G z.2 i * coordDeriv i φ (blend X G t z)) (μ.prod ν) :=
    ((hiG i).comp_snd μ).mul_bdd
      (((coord_smooth hφ i).continuous.measurable.comp hm).aestronglyMeasurable)
      (c := L) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hL _ _)
  simp only [slope, sub_mul, mul_assoc (cos t), mul_assoc (sin t)]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => ((hx i).const_mul (cos t)).sub ((hy i).const_mul (sin t))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, sin t * cos t * ((Fintype.card ι : ℝ) * (A * B)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_sub ((hx i).const_mul _) ((hy i).const_mul _),
        integral_const_mul, integral_const_mul]
      unfold blend
      rw [stein_product hX hG hiX hiΓ hs i (coord_smooth hφ i) (hL i) (hb i),
        stein_product_right hX hG hiG hg i (coord_smooth hφ i) (hL i) (hb i),
        ← mul_assoc, ← mul_assoc (sin t), mul_comm (cos t) (sin t),
        ← mul_sub, abs_mul, abs_of_nonneg ht0, ← Finset.sum_sub_distrib]
      apply mul_le_mul_of_nonneg_left _ ht0
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc : Continuous (coordDeriv j (coordDeriv i φ)) :=
        (((coord_smooth hφ i).fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
      exact pair_error hX hG (hiΓ i j) (he i j) hc hB (hb i j) _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem one_side {f g : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Set.Icc 0 (π / 2), g t ≤ sin t * cos t * C) :
    f (π / 2) - f 0 ≤ C / 2 := by
  have h (t : ℝ) : HasDerivAt (fun u => sin u ^ 2 * (C / 2) - f u)
      (sin t * cos t * C - g t) t := by
    convert (((Real.hasDerivAt_sin t).fun_pow 2).mul_const (C / 2)).sub (hd t) using 1
    norm_num
    ring
  have hm : MonotoneOn (fun u => sin u ^ 2 * (C / 2) - f u) (Set.Icc 0 (π / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (h x).continuousAt.continuousWithinAt)
      (fun x _ => (h x).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (hb x (interior_subset hx)))
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have hv := hm (Set.left_mem_Icc.mpr hp) (Set.right_mem_Icc.mpr hp) hp
  simp only [sin_zero, sin_pi_div_two, one_pow, zero_pow (by decide : 2 ≠ 0),
    one_mul, zero_mul] at hv
  linarith

private theorem endpoints {f g : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Set.Icc 0 (π / 2), |g t| ≤ sin t * cos t * C) :
    |f (π / 2) - f 0| ≤ C / 2 := by
  apply abs_sub_le_iff.mpr
  refine ⟨one_side hd (fun t ht => (le_abs_self _).trans (hb t ht)), ?_⟩
  have h := one_side (f := fun t => -f t) (g := fun t => -g t) (C := C)
    (fun t => (hd t).neg) (fun t ht => (neg_le_abs _).trans (hb t ht))
  linarith

/-- Integrate the Stein interpolation derivative for a smooth test. The factor
one half is the change of sin²(t)/2 over the full interpolation interval. -/
theorem stein_hessian_comparison (hX : Measurable X) (hG : Measurable G)
    (hiX : ∀ i, Integrable (fun ω => X ω i) μ) (hiG : ∀ i, Integrable (fun ω => G ω i) ν)
    (hiΓ : ∀ i j, Integrable (Γ i j) μ)
    (hs : SteinIdentity μ X Γ) (hg : SteinIdentity ν G (fun i j _ => S i j))
    (he : ∀ i j, (∫ ω, |Γ i j ω - S i j| ∂μ) ≤ A) :
    HessianComparison (μ.map X) (ν.map G) (A * (Fintype.card ι : ℝ) ^ 2 / 2) := by
  intro φ hφ ht hL B hB hb
  obtain ⟨L, hL⟩ := hL
  have h := endpoints (mean_deriv hX hG hiX hiG hφ ht hL)
    (slope_bound hX hG hiX hiG hiΓ hs hg he hφ hL hB hb)
  simp only [blend, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, zero_smul, one_smul,
    zero_add, add_zero] at h
  rw [integral_fun_fst (fun ω => φ (X ω)), integral_fun_snd (fun ω => φ (G ω))] at h
  rw [integral_map hX.aemeasurable hφ.continuous.aestronglyMeasurable,
    integral_map hG.aemeasurable hφ.continuous.aestronglyMeasurable]
  simp only [probReal_univ, one_smul] at h
  exact h.trans_eq (by ring)

/-- Lemma 22(iii), Step 5. Entrywise mean absolute control of the Stein
discrepancy implies the smoothed total variation estimate (60). -/
theorem stein_smooth_tv {η : ℝ} (hX : Measurable X) (hG : Measurable G)
    (hiX : ∀ i, Integrable (fun ω => X ω i) μ) (hiG : ∀ i, Integrable (fun ω => G ω i) ν)
    (hiΓ : ∀ i j, Integrable (Γ i j) μ)
    (hs : SteinIdentity μ X Γ) (hg : SteinIdentity ν G (fun i j _ => S i j))
    (hA : 0 ≤ A) (he : ∀ i j, (∫ ω, |Γ i j ω - S i j| ∂μ) ≤ A) (hη : 0 < η) :
    eventTV (smoothLaw (μ.map X) η) (smoothLaw (ν.map G) η) ≤
      A * (Fintype.card ι : ℝ) ^ 2 / η ^ 2 := by
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ν.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have h := stein_hessian_comparison hX hG hiX hiG hiΓ hs hg he
  exact (smoothLaw_tv_bound (by positivity) hη h).trans_eq (by ring)

end GraphClustering.Cycle
end
