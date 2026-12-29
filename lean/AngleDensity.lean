module

public import AngleSlice

/-! A version of the angular density defined at every angle. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Angular

variable {n p : ℕ}
variable {F G : Weight p} {w : E p} {y : ℝ}


def pairLaw (p : ℕ) := (stdGaussian (E p)).prod (stdGaussian (E p))
def angularLaw (F : Weight p) :=
  ((pairLaw p).withDensity (Function.uncurry F)).map (Function.uncurry scaled)

theorem density_int (hp : 1 < p) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ z, F z.1 z.2 ∂pairLaw p) = ∫⁻ y, density F y := by
  have h : (∫⁻ z, F z.1 z.2 ∂pairLaw p) =
      ∫⁻ w, ∫⁻ v, F w v ∂stdGaussian (E p) ∂stdGaussian (E p) :=
    lintegral_prod _ hF.aemeasurable
  have hd : density F = (band p).indicator
      (fun y => ∫⁻ w, fiber F w y ∂stdGaussian (E p)) := by
    ext y
    by_cases hy : y ∈ band p <;> simp [density,hy]
  rw [h,hd,lintegral_indicator (show MeasurableSet (band p) from measurableSet_Ioo),
    lintegral_lintegral_swap (f := fun y w => fiber F w y)
      (mfiber hF measurable_snd measurable_fst).aemeasurable]
  exact lintegral_congr_ae ((gaussian_ne (by omega : 0 < p)).mono
    (fun _ hw => fiber_int hp hw hF))

theorem slice_zero {g : E p} (hg : ‖across (direction w) g‖ = 0) :
    slice F w g y = 0 := by simp [slice,rayMass,slopeAt,hg]

theorem on_slice (hp : 0 < p) (hw : w ≠ 0) (hy : y ∈ band p)
    {L : ℝ≥0∞ → ℝ≥0∞} (h0 : L 0 = 0) (ha : ∀ a b, L (a+b) = L a + L b)
    (hm : ∀ a b, L (a*b) = a * L b)
    (he : ∀ v, scaled w v = y → G w v = L (F w v)) (g : E p) :
    slice G w g y = L (slice F w g y) := by
  rcases (norm_nonneg (across (direction w) g)).eq_or_lt with hg|hg
  · rw [slice_zero hg.symm,slice_zero hg.symm,h0]
  · rw [slice,slice,hm,ha,he _ (ray_scaled hp hw g hg hy (by norm_num : |(1:ℝ)| = 1)),
      he _ (ray_scaled hp hw g hg hy (by norm_num : |(-1:ℝ)| = 1))]

def retain (F : Weight p) (S : Set ℝ) : Weight p :=
  fun w v => if scaled w v ∈ S then F w v else 0

theorem mretain (hF : Measurable (Function.uncurry F)) {S : Set ℝ} (hs : MeasurableSet S) :
    Measurable (Function.uncurry (retain F S)) :=
  Measurable.ite (mscaled hs) hF measurable_const

theorem density_retain (hp : 0 < p) (F : Weight p) (S : Set ℝ) :
    density (retain F S) = S.indicator (density F) := by
  ext y
  by_cases hy : y ∈ band p
  · have he (w : E p) (hw : w ≠ 0) (g : E p) :
        slice (retain F S) w g y = if y ∈ S then slice F w g y else 0 := by
      apply on_slice (F := F) (L := fun a => if y ∈ S then a else 0) hp hw hy
      · simp
      · intro a b; split <;> simp
      · intro a b; split <;> simp
      · intro v hv; simp only [retain,hv]
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h,density,density,ite_eq_left hy,ite_eq_left hy]
      apply lintegral_congr_ae
      filter_upwards [gaussian_ne hp] with w hw
      exact lintegral_congr fun g => (he w hw g).trans (ite_eq_left h)
    · rw [Set.indicator_of_notMem h,density,ite_eq_left hy]
      rw [← lintegral_zero (μ := stdGaussian (E p))]
      apply lintegral_congr_ae
      filter_upwards [gaussian_ne hp] with w hw
      simp [fiber,he w hw,h]
  · by_cases h : y ∈ S <;> simp [density,h,hy]

theorem angular_density (hp : 1 < p) (hF : Measurable (Function.uncurry F)) :
    angularLaw F = volume.withDensity (density F) := by
  ext S hs
  rw [angularLaw,Measure.map_apply mscaled hs,withDensity_apply _ (mscaled hs),
    withDensity_apply _ hs,← lintegral_indicator hs,← density_retain (by omega : 0 < p),
    ← density_int hp (mretain hF hs),← lintegral_indicator (mscaled hs)]
  refine lintegral_congr fun z => ?_
  by_cases h : scaled z.1 z.2 ∈ S <;> simp [Function.uncurry,retain,h]

theorem density_support (F : Weight p) (hy : y ∉ Set.Icc 0 (√p)) : density F y = 0 :=
  ite_eq_right (fun h => hy (Set.Ioo_subset_Icc_self h))

/-- A conditional bound at just one angle suffices. Neither a uniform
bound in the angle nor regularity of the multiplier is used. -/
theorem density_compare (hp : 0 < p) (hF : Measurable (Function.uncurry F)) {c : ℝ≥0∞}
    (h : ∀ w v, scaled w v = y → G w v ≤ c * F w v) :
    density G y ≤ c * density F y := by
  by_cases hy : y ∈ band p
  · rw [density,density,ite_eq_left hy,ite_eq_left hy,
      ← lintegral_const_mul _ (show Measurable (fun w => fiber F w y) from
        mfiber hF measurable_id measurable_const)]
    apply lintegral_mono_ae
    filter_upwards [gaussian_ne hp] with w hw
    rw [fiber,fiber,← lintegral_const_mul _ (show Measurable (fun g => slice F w g y) from
      mslice hF measurable_const measurable_id measurable_const)]
    apply lintegral_mono
    intro g
    rcases (norm_nonneg (across (direction w) g)).eq_or_lt with hg|hg
    · simp only [slice_zero hg.symm,zero_le]
    · change slice G w g y ≤ c * slice F w g y
      unfold slice
      rw [mul_left_comm c, mul_add c]
      exact mul_le_mul_right (add_le_add
        (h _ _ (ray_scaled hp hw g hg hy (by norm_num : |(1:ℝ)| = 1)))
        (h _ _ (ray_scaled hp hw g hg hy (by norm_num : |(-1:ℝ)| = 1)))) _
  · simp [density,hy]

theorem density_bound (hp : 3 ≤ p) (hy : y ∈ band p) {c : ℝ≥0∞}
    (h : ∀ w v, scaled w v = y → F w v ≤ c ∧ (2*√p < ‖v‖ → F w v = 0)) :
    density F y ≤ 4 * ex (decay p y) * c := by
  have hp' : 0 < p := by omega
  rw [density,ite_eq_left hy]
  refine le_trans (b := ∫⁻ _w : E p, 4*ex (decay p y)*c ∂stdGaussian (E p))
    (lintegral_mono_ae ?_) (by simp)
  filter_upwards [gaussian_ne hp'] with w hw
  let u := direction w
  have hu : ‖u‖ = 1 := unit hw
  refine le_trans (b := ∫⁻ g, upperMass p ‖across u g‖ y * (c+c) ∂stdGaussian (E p))
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [across_ne hu (by omega : 1 < p)] with g hg
    have ha := h _ _ (ray_scaled hp' hw g hg hy (by norm_num : |(1:ℝ)| = 1))
    have hb := h _ _ (ray_scaled hp' hw g hg hy (by norm_num : |(-1:ℝ)| = 1))
    rw [ray_norm hu _ _ (by norm_num : |(1:ℝ)| = 1)] at ha
    rw [ray_norm hu _ _ (by norm_num : |(-1:ℝ)| = 1)] at hb
    by_cases hs : √(‖across u g‖^2 + coordAt p ‖across u g‖ y ^2) ≤ 2*√p
    · exact mul_le_mul' (ray_bound (by positivity) (norm_nonneg _) hy hs)
        (add_le_add ha.1 hb.1)
    · simp only [slice,ha.2 (lt_of_not_ge hs),hb.2 (lt_of_not_ge hs),zero_add,mul_zero,zero_le]
  · have hm : Measurable (fun g => upperMass p ‖across u g‖ y) := by
      have hx : Measurable (fun g => across u g) := macross measurable_const measurable_id
      unfold upperMass
      exact measurable_const.mul (mex (measurable_const.mul (hx.norm.pow_const 2)))
    rw [lintegral_mul_const _ hm]
    exact (mul_le_mul_left (upperMass_int hu hp hy) (c+c)).trans_eq (by ring)

end GraphClustering.Angular
end
