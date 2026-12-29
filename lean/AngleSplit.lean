module

public import ProbeScalar
public import ProbeHistory

/-! Gaussian disintegration along an arbitrary unit vector. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Angular

variable {n p : ℕ}
variable {u : E p}


def across (u g : E p) := g - ⟪u,g⟫ • u
def splice (u g : E p) (x : ℝ) := across u g + x • u

theorem across_dot (hu : ‖u‖ = 1) (g : E p) : ⟪u,across u g⟫ = 0 := by
  simp [across,inner_sub_right,real_inner_smul_right,hu]

theorem across_norm (hu : ‖u‖ = 1) (g : E p) :
    ‖across u g‖^2 = ‖g‖^2 - ⟪u,g⟫^2 := by
  rw [across,norm_sub_sq_real,norm_smul,real_inner_smul_right,Real.norm_eq_abs,hu,
    mul_one,sq_abs,real_inner_comm g u]
  ring

theorem splice_dot (hu : ‖u‖ = 1) (g : E p) (x : ℝ) : ⟪u,splice u g x⟫ = x := by
  simp [splice,inner_add_right,real_inner_smul_right,hu,across_dot hu]

theorem splice_norm (hu : ‖u‖ = 1) (g : E p) (x : ℝ) :
    ‖splice u g x‖^2 = ‖across u g‖^2 + x^2 := by
  rw [splice,norm_add_sq_real,norm_smul,real_inner_smul_right,Real.norm_eq_abs,hu,
    mul_one,sq_abs,real_inner_comm u _,across_dot hu]
  ring

theorem splice_law (hu : ‖u‖ = 1) :
    ((stdGaussian (E p)).prod (gaussianReal 0 1)).map
      (fun z => splice u z.1 z.2) = stdGaussian (E p) := by
  let μ := (stdGaussian (E p)).prod (gaussianReal 0 1)
  let f := fun z : WithLp 2 (E p × ℝ) => splice u z.ofLp.1 z.ofLp.2
  have hf : Measurable f := by
    have he : Continuous (fun z : E p × ℝ => splice u z.1 z.2) := by
      unfold splice across
      fun_prop
    exact he.measurable.comp (WithLp.measurable_ofLp _ _)
  change (μ.map (f ∘ WithLp.toLp 2)) = _
  rw [← Measure.map_map hf (WithLp.measurable_toLp _ _)]
  apply Measure.ext_of_charFun
  funext t
  rw [char_transpose _ _ hf t (WithLp.toLp 2 (across u t,⟪u,t⟫)) (by
    intro z
    rw [WithLp.prod_inner_apply,Real.inner_apply]
    simp only [f,splice,across,inner_add_left,inner_sub_left,inner_sub_right,
      real_inner_smul_right,real_inner_smul_left]
    rw [real_inner_comm u z.ofLp.1]
    ring), charFun_prod, charFun_stdGaussian, charFun_gaussianReal,
    charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  simp only [← Complex.ofReal_pow,across_norm hu]
  push_cast
  ring

theorem split_gaussian (hu : ‖u‖ = 1) (f : E p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f w ∂stdGaussian (E p)) =
      ∫⁻ g, ∫⁻ x, f (splice u g x) ∂gaussianReal 0 1 ∂stdGaussian (E p) := by
  have hm : Measurable (fun z : E p × ℝ => splice u z.1 z.2) := by
    unfold splice across
    fun_prop
  have he := lintegral_map (μ := (stdGaussian (E p)).prod (gaussianReal 0 1)) hf hm
  rw [splice_law hu] at he
  exact he.trans (lintegral_prod _ (hf.comp hm).aemeasurable)

theorem coordinate_law (hu : ‖u‖ = 1) :
    (stdGaussian (E p)).map (fun w => ⟪u,w⟫) = gaussianReal 0 1 := by
  have hm : Measurable (fun z : E p × ℝ => splice u z.1 z.2) := by
    unfold splice across
    fun_prop
  rw [← splice_law hu,Measure.map_map (by fun_prop) hm]
  simpa only [Function.comp_def,splice_dot hu] using
    (Measure.map_snd_prod (μ := stdGaussian (E p)) (ν := gaussianReal 0 1)).trans
      (by simp)

theorem coordinate_ne (hu : ‖u‖ = 1) : ∀ᵐ g ∂stdGaussian (E p), ⟪u,g⟫ ≠ 0 := by
  have h : ∀ᵐ x ∂(stdGaussian (E p)).map (fun w => ⟪u,w⟫), x ≠ 0 := by
    rw [coordinate_law hu]
    apply (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    change ∀ᵐ x : ℝ ∂volume, x ≠ 0
    rw [ae_iff]
    simp
  exact ae_of_ae_map (p := fun x : ℝ => x ≠ 0) (by fun_prop) h

theorem gaussian_ne (hp : 0 < p) : ∀ᵐ g ∂stdGaussian (E p), g ≠ 0 := by
  let u : E p := EuclideanSpace.single ⟨0,hp⟩ 1
  have hu : ‖u‖ = 1 := by simp [u,EuclideanSpace.single,PiLp.norm_single]
  filter_upwards [coordinate_ne hu] with g hg
  exact fun he => hg (by simp [he])

theorem across_ne (hu : ‖u‖ = 1) (hp : 1 < p) :
    ∀ᵐ g ∂stdGaussian (E p), 0 < ‖across u g‖ := by
  obtain ⟨hf,hv⟩ := normalize_spec (ready_zero (n := 0) hu).2 hp
    (x := 0) (by intro _ _; simp)
  have h := hf 0 (by decide)
  simp only [Q,initial,Function.update_self] at h hv
  filter_upwards [coordinate_ne hv] with g hg
  apply norm_pos_iff.mpr
  intro he
  apply hg
  have he' := sub_eq_zero.mp he
  exact (congrArg (fun x => ⟪_,x⟫) he').trans (by
    rw [real_inner_smul_right,real_inner_comm u _,h,mul_zero])

end GraphClustering.Angular
end
