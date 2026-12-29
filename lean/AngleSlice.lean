module

public import ProbeScore
public import AngleDecay

/-! Pointwise angular slices of nonnegative weights on two Gaussian vectors. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Angular

variable {n p : ℕ}
variable {w u : E p} {y : ℝ}


def direction (w : E p) := ‖w‖⁻¹ • w
def cosine (w v : E p) := ⟪w,v⟫/(‖w‖*‖v‖)
def scaled (w v : E p) := √p*|cosine w v|

theorem unit (hw : w ≠ 0) : ‖direction w‖ = 1 := by
  have := norm_pos_iff.mpr hw
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ this.ne']

theorem scaled_eq (w v : E p) :
    scaled w v = √p * |⟪direction w,v⟫|/‖v‖ := by
  rw [scaled,cosine,direction,real_inner_smul_left,abs_mul,abs_inv,abs_norm,abs_div,
    abs_mul,abs_norm,abs_norm]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem mscaled : Measurable (Function.uncurry (scaled (p := p))) := by
  change Measurable (fun z : E p × E p => √p*|⟪z.1,z.2⟫/(‖z.1‖*‖z.2‖)|)
  have h : Measurable (fun z : E p × E p => ⟪z.1,z.2⟫) := by fun_prop
  simp only [← Real.norm_eq_abs]
  exact measurable_const.mul (h.div (measurable_fst.norm.mul measurable_snd.norm)).norm

def ray (u g : E p) (y : ℝ) (s : ℝ) :=
  splice u g (s*coordAt p ‖across u g‖ y)

theorem ray_norm (hu : ‖u‖ = 1) (g : E p) (y : ℝ) {s : ℝ} (hs : |s| = 1) :
    ‖ray u g y s‖ = √(‖across u g‖^2+(coordAt p ‖across u g‖ y)^2) := by
  have h : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  rw [ray,← Real.sqrt_sq (norm_nonneg _),splice_norm hu,mul_pow,h,one_mul]

theorem ray_scaled (hp : 0 < p) (hw : w ≠ 0) (g : E p)
    (hg : 0 < ‖across (direction w) g‖) (hy : y ∈ band p) {s : ℝ} (hs : |s| = 1) :
    scaled w (ray (direction w) g y s) = y := by
  rw [scaled_eq,ray_norm (unit hw) g y hs,ray,splice_dot (unit hw),abs_mul,hs,
    one_mul,abs_of_pos (coord_pos hg hy)]
  exact y_coord (by positivity) hg hy

abbrev Weight (p : ℕ) := E p → E p → ℝ≥0∞

def slice (F : Weight p) (w g : E p) (y : ℝ) :=
  rayMass p ‖across (direction w) g‖ y *
    (F w (ray (direction w) g y 1) + F w (ray (direction w) g y (-1)))

variable {Ω : Type} [MeasurableSpace Ω] {a g : Ω → E p} {f : Ω → ℝ}
variable {F : Weight p}

theorem mdir (ha : Measurable a) : Measurable (fun z => direction (a z)) :=
  ha.norm.inv.smul ha

theorem macross (ha : Measurable a) (hg : Measurable g) :
    Measurable (fun z => across (a z) (g z)) := by
  exact hg.sub ((minner ha hg).smul ha)

theorem mray (ha : Measurable a) (hg : Measurable g) (hf : Measurable f) (s : ℝ) :
    Measurable (fun z => ray (a z) (g z) (f z) s) :=
  (macross ha hg).add (((measurable_const (a := s)).mul
    (mcoord (macross ha hg).norm hf p)).smul ha)

theorem mslice (hF : Measurable (Function.uncurry F))
    (ha : Measurable a) (hg : Measurable g) (hf : Measurable f) :
    Measurable (fun z => slice F (a z) (g z) (f z)) :=
  (mrayMass (macross (mdir ha) hg).norm hf p).mul
    ((hF.comp (ha.prodMk (mray (mdir ha) hg hf 1))).add
      (hF.comp (ha.prodMk (mray (mdir ha) hg hf (-1)))))

def fiber (F : Weight p) (w : E p) (y : ℝ) :=
  ∫⁻ g, slice F w g y ∂stdGaussian (E p)

def density (F : Weight p) (y : ℝ) :=
  if y ∈ band p then ∫⁻ w, fiber F w y ∂stdGaussian (E p) else 0

theorem mfiber (hF : Measurable (Function.uncurry F))
    (ha : Measurable a) (hf : Measurable f) :
    Measurable (fun z => fiber F (a z) (f z)) :=
  Measurable.lintegral_prod_right' (mslice hF (ha.comp measurable_fst)
    measurable_snd (hf.comp measurable_fst))

theorem mdensity (hF : Measurable (Function.uncurry F)) : Measurable (density F) :=
  Measurable.ite measurableSet_Ioo
    (Measurable.lintegral_prod_right' (mfiber hF measurable_snd measurable_fst)) measurable_const

theorem fiber_int (hp : 1 < p) (hw : w ≠ 0) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ v, F w v ∂stdGaussian (E p)) = ∫⁻ y in band p, fiber F w y := by
  have hf : Measurable (F w) := hF.comp (measurable_const.prodMk measurable_id)
  rw [split_gaussian (unit hw) _ hf]
  unfold fiber
  rw [lintegral_lintegral_swap (f := fun y g => slice F w g y)
    (mslice hF measurable_const measurable_snd measurable_fst).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [across_ne (unit hw) hp] with g hg
  have h : Measurable (fun x => F w (splice (direction w) g x)) :=
    hf.comp (show Measurable (splice (direction w) g) by unfold splice; fun_prop)
  simpa only [slice,ray,one_mul,neg_one_mul] using ray_gaussian
    (by positivity : 0 < (p:ℝ)) hg h

end GraphClustering.Angular
end
