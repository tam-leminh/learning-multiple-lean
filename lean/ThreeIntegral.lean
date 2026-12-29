module

public import ThreeProduct
public import AngleDensity

/-! Two restricted likelihoods with a common observation and arbitrary further restrictions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Three

variable {n p : ℕ}
variable (r : Rows n) (θ ϕ : Law)
variable {K : ℝ} {z : E n} {w : E p}
variable {b : ℝ} {v : E p}


abbrev Record (n p : ℕ) := (E p × E p) × (E n × E n) × Data n p
abbrev Test (n p : ℕ) := Record n p → ℝ≥0∞

def kernelAt (K : ℝ) (F : Test n p) (w v : E p) (z x : E n) (Y : Data n p) :=
  if Keep r θ K w z ∧ Keep r ϕ K v x then
    likelihood (M r θ w z) Y * likelihood (M r ϕ v x) Y * F ((w,v),(z,x),Y)
  else 0

def productWeight (K : ℝ) (F : Test n p) : Weight p :=
  fun w v => ∫⁻ z, ∫⁻ x, ∫⁻ Y, kernelAt r θ ϕ K F w v z x Y ∂stdGaussian (Data n p)
    ∂stdGaussian (E n) ∂stdGaussian (E n)

def conditional (F : Test n p) (w v : E p) (z x : E n) :=
  ∫⁻ Y, F ((w,v),(z,x),Y+(M r θ w z + M r ϕ v x)) ∂stdGaussian (Data n p)

def angleMeasure (K : ℝ) (F : Test n p) :=
  angularLaw (productWeight r θ ϕ K F)

def angleDensity (K : ℝ) (F : Test n p) :=
  density (productWeight r θ ϕ K F)

variable {Ω : Type} [MeasurableSpace Ω]
variable {g h : Ω → E p} {a d : Ω → E n} {u : Ω → Data n p} {F : Test n p}

theorem mM (hg : Measurable g) (ha : Measurable a) :
    Measurable (fun t => M r θ (g t) (a t)) :=
  mfeature ((scaleRows r θ).continuous.measurable.comp ha) hg _

theorem mkernelAt (K : ℝ) (hF : Measurable F)
    (hg : Measurable g) (hh : Measurable h) (ha : Measurable a)
    (hd : Measurable d) (hu : Measurable u) :
    Measurable (fun t => kernelAt r θ ϕ K F (g t) (h t) (a t) (d t) (u t)) :=
  Measurable.ite ((mkeep r θ hg ha K).inter (mkeep r ϕ hh hd K))
    (((mlike (mM r θ hg ha) hu).mul (mlike (mM r ϕ hh hd) hu)).mul
      (hF.comp ((hg.prodMk hh).prodMk ((ha.prodMk hd).prodMk hu)))) measurable_const

theorem mproductWeight (K : ℝ) (hF : Measurable F) :
    Measurable (Function.uncurry (productWeight r θ ϕ K F)) := by
  have h₁ : Measurable (fun s : ((E p × E p) × E n) × E n =>
      ∫⁻ Y, kernelAt r θ ϕ K F s.1.1.1 s.1.1.2 s.1.2 s.2 Y ∂stdGaussian (Data n p)) :=
    Measurable.lintegral_prod_right' (mkernelAt r θ ϕ K hF measurable_fst.fst.fst.fst
      measurable_fst.fst.fst.snd measurable_fst.fst.snd measurable_fst.snd measurable_snd)
  exact h₁.lintegral_prod_right'.lintegral_prod_right'

theorem angle_density (hp : 1 < p) (K : ℝ) (hF : Measurable F) :
    angleMeasure r θ ϕ K F = volume.withDensity (angleDensity r θ ϕ K F) :=
  angular_density hp (mproductWeight r θ ϕ K hF)

theorem product_kernel (K : ℝ) (hF : Measurable F) (w v : E p) (z x : E n) :
    (∫⁻ Y, kernelAt r θ ϕ K F w v z x Y ∂stdGaussian (Data n p)) =
      if Keep r θ K w z ∧ Keep r ϕ K v x then ex ⟪M r θ w z,M r ϕ v x⟫ *
        conditional r θ ϕ F w v z x else 0 := by
  unfold kernelAt
  split
  · exact Angular.kernel _ _
      (f := fun Y => F ((w,v),(z,x),Y))
      (hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  · simp

def AtAngle (K : ℝ) (F : Test n p) (y : ℝ) (c : ℝ≥0∞) :=
  ∀ w v z x, Keep r θ K w z → Keep r ϕ K v x → scaled w v = y →
    conditional r θ ϕ F w v z x ≤ c

theorem unit_angle (K y : ℝ) : AtAngle r θ ϕ K (p := p) 1 y 1 := by
  intro w v z x _ _ _
  simp [conditional]

theorem weight_bound (s : Sizing n p b K) (hF : Measurable F) {y : ℝ} {c : ℝ≥0∞}
    (hA : AtAngle r θ ϕ K F y c) (he : scaled w v = y) :
    productWeight r θ ϕ K F w v ≤ ex (angularGain θ ϕ b K n y) * c ∧
    (2*√p < ‖v‖ → productWeight r θ ϕ K F w v = 0) := by
  by_cases hv : Radial K v
  · refine ⟨?_,fun h => False.elim ((hv.size s.cols).not_gt h)⟩
    let C := ex (angularGain θ ϕ b K n y)*c
    refine le_trans (b := ∫⁻ _z : E n, C ∂stdGaussian (E n)) (lintegral_mono ?_) (by simp [C])
    intro z
    by_cases hz : Keep r θ K w z
    · have hm : Measurable (fun x => ex ⟪M r θ w z,M r ϕ v x⟫) := by
        simp only [mean_pair]
        exact mex (minner measurable_const measurable_id)
      refine le_trans (b := ∫⁻ x, ex ⟪M r θ w z,M r ϕ v x⟫*c ∂stdGaussian (E n))
        (lintegral_mono ?_) ?_
      · intro x
        dsimp only
        rw [product_kernel r θ ϕ K hF]
        split
        · rename_i h
          exact mul_le_mul_right (hA w v z x hz h.2 he) _
        · exact bot_le
      · dsimp only [C]
        rw [lintegral_mul_const _ hm,← he]
        exact mul_le_mul_left (conditional_exp r θ ϕ s hz hv) _
    · simp [kernelAt,hz]
  · have he' : productWeight r θ ϕ K F w v = 0 := by
      simp [productWeight,kernelAt,Keep,hv]
    simp [he']

end GraphClustering.Three
end
