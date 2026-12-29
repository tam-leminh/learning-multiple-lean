module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Gaussian columns and independent unexplored noise. All identities hold
for arbitrary nonnegative measurable tests, including indicators. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe


abbrev V (I : Type) := EuclideanSpace ℝ I
abbrev Mat (I J : Type) [Fintype I] [Fintype J] := V J →L[ℝ] V I
abbrev End (I : Type) [Fintype I] := Mat I I

open InnerProductSpace ContinuousLinearMap

variable {I J : Type} [Fintype I] [Fintype J]

/-- Standard independent entries, viewed as a linear operator. -/
def matrix (z : V (I × J)) : Mat I J :=
  ∑ i, ∑ j, z (i,j) • rankOne ℝ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

def noise (I J : Type) [Fintype I] [Fintype J] : Measure (Mat I J) :=
  (stdGaussian (V (I × J))).map matrix

theorem matrix_continuous : Continuous (matrix (I := I) (J := J)) := by
  unfold matrix
  fun_prop

instance noise_prob : IsProbabilityMeasure (noise I J) :=
  by
    constructor
    rw [noise, Measure.map_apply matrix_continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Coordinates of a rank-one update. -/
def outer (x : V I) (y : V J) : V (I × J) :=
  WithLp.toLp 2 (fun ij => x ij.1 * y ij.2)

theorem matrix_pair (z : V (I × J)) (x : V I) (y : V J) :
    ⟪matrix z y,x⟫ = ⟪z,outer x y⟫ := by
  simp [matrix, sum_apply, sum_inner, smul_apply, rankOne_apply, outer, PiLp.inner_apply,
    Fintype.sum_prod_type, mul_comm, mul_left_comm]

omit [Fintype I] [Fintype J] in
theorem outer_continuous : Continuous (fun p : V I × V J => outer p.1 p.2) := by
  unfold outer
  fun_prop

theorem outer_pair (x u : V I) (y v : V J) :
    ⟪outer x y,outer u v⟫ = ⟪x,u⟫ * ⟪y,v⟫ := by
  simp only [PiLp.inner_apply, outer, Real.inner_apply, Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem matrix_outer (x : V I) (y : V J) :
    matrix (outer x y) = rankOne ℝ x y := by
  ext1 v
  apply ext_inner_right ℝ
  intro u
  rw [matrix_pair, outer_pair,rankOne_apply,real_inner_smul_left,mul_comm]

theorem matrix_sub (a b : V (I × J)) : matrix (a - b) = matrix a - matrix b := by
  ext1 y
  apply ext_inner_right ℝ
  intro x
  rw [sub_apply,inner_sub_left,matrix_pair,inner_sub_left,matrix_pair,matrix_pair]

theorem matrix_transpose (z : V (I × J)) : adjoint (matrix z) =
    matrix (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm I J) z) := by
  ext1 x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, real_inner_comm, matrix_pair, matrix_pair]
  simp only [PiLp.inner_apply, outer, Fintype.sum_prod_type, Real.inner_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (x _)]
  rfl

theorem noise_transpose : (noise I J).map adjoint = noise J I := by
  have he := stdGaussian_map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm I J))
  rw [noise, noise, Measure.map_map adjoint.continuous.measurable matrix_continuous.measurable,
    ← he, Measure.map_map matrix_continuous.measurable (by fun_prop)]
  exact congrArg (fun f => (stdGaussian (V (I × J))).map f) (funext matrix_transpose)

/-- Orthogonal projection away from one right direction. -/
def erase (q : V J) (z : V (I × J)) := z - outer (matrix z q) q

theorem erase_continuous (q : V J) : Continuous (erase (I := I) q) := by
  have h : Continuous (fun z : V (I × J) => matrix z q) :=
    matrix_continuous.clm_apply continuous_const
  have hp : Continuous (fun z : V (I × J) => (matrix z q,q)) := h.prodMk continuous_const
  have h' : Continuous (fun z : V (I × J) => outer (matrix z q) q) :=
    outer_continuous.comp hp
  exact continuous_id.sub h'

theorem erase_pair (q : V J) (z b : V (I × J)) :
    ⟪erase q z,b⟫ = ⟪z,erase q b⟫ := by
  rw [erase,erase,inner_sub_left,inner_sub_right,
    real_inner_comm b (outer _ _),← matrix_pair,← matrix_pair,real_inner_comm (matrix z q)]

theorem erase_kill (q : V J) (hq : ‖q‖ = 1) (z : V (I × J)) :
    matrix (erase q z) q = 0 := by
  rw [erase,matrix_sub,sub_apply,matrix_outer,rankOne_apply,real_inner_self_eq_norm_sq,
    hq,one_pow,one_smul,sub_self]

theorem norm_expose (q : V J) (hq : ‖q‖ = 1) (x : V I) (b : V (I × J)) :
    ‖outer x q + erase q b‖^2 = ‖x‖^2 + ‖erase q b‖^2 := by
  rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq, outer_pair, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hq, real_inner_comm, ← matrix_pair, erase_kill q hq]
  simp

theorem char_transpose {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ E]
    [InnerProductSpace ℝ F] [BorelSpace F] (μ : Measure E) (f : E → F) (hf : Measurable f)
    (x : F) (y : E) (he : ∀ z, ⟪f z,x⟫ = ⟪z,y⟫) :
    charFun (μ.map f) x = charFun μ y := by
  rw [charFun_apply, integral_map hf.aemeasurable (by fun_prop), charFun_apply]
  simp only [he]

theorem split_law (q : V J) (hq : ‖q‖ = 1) :
    (stdGaussian (V (I × J))).map (fun z => (matrix z q,erase q z)) =
      (stdGaussian (V I)).prod ((stdGaussian (V (I × J))).map (erase q)) := by
  let L := WithLp.toLp 2 (V := V I × V (I × J))
  have hL : Measurable L := WithLp.measurable_toLp _ _
  have hm : Continuous (fun z : V (I × J) => (matrix z q,erase q z)) :=
    (matrix_continuous.clm_apply continuous_const).prodMk (erase_continuous q)
  have hinj : Function.Injective (Measure.map L) := by
    apply Function.LeftInverse.injective (g := Measure.map WithLp.ofLp)
    intro μ
    rw [Measure.map_map (WithLp.measurable_ofLp _ _) hL]
    exact Measure.map_id
  apply hinj
  apply Measure.ext_of_charFun
  funext t
  let x := t.ofLp.1
  let b := t.ofLp.2
  rw [Measure.map_map hL hm.measurable, charFun_prod]
  rw [char_transpose _ _ (hL.comp hm.measurable) t (outer x q + erase q b) (by
    intro z
    change ⟪WithLp.toLp 2 (matrix z q,erase q z),t⟫ = _
    rw [WithLp.prod_inner_apply,inner_add_right]
    exact congrArg₂ (· + ·) (matrix_pair z x q) (erase_pair q z b))]
  rw [char_transpose _ _ (erase_continuous q).measurable b (erase q b)
    (fun z => erase_pair q z b)]
  rw [charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_pow, norm_expose q hq, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_pow]
  change _ = - (‖x‖ : ℂ)^2 / 2 + - (‖erase q b‖ : ℂ)^2 / 2
  ring

/-- For any statistic using the other columns through their restriction to the
orthogonal complement of q, the exposed column can be drawn independently. -/
theorem fresh_col (q : V J) (hq : ‖q‖ = 1) (f : V I → Mat I J → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f))
    (hi : ∀ x Z, f x Z = f x (Z - rankOne ℝ (Z q) q)) :
    (∫⁻ Z, f (Z q) Z ∂noise I J) =
      ∫⁻ x, ∫⁻ Z, f x Z ∂noise I J ∂stdGaussian (V I) := by
  have hm : Measurable (fun p : V I × V (I × J) => f p.1 (matrix p.2)) :=
    hf.comp (measurable_fst.prodMk (matrix_continuous.measurable.comp measurable_snd))
  have h := lintegral_map (μ := stdGaussian (V (I × J))) hm ((matrix_continuous.clm_apply
    (continuous_const (y := q))).prodMk (erase_continuous q)).measurable
  rw [split_law q hq,lintegral_prod _ hm.aemeasurable] at h
  have hm' : Measurable (fun Z : Mat I J => f (Z q) Z) :=
    hf.comp ((continuous_id.clm_apply continuous_const).prodMk continuous_id).measurable
  rw [noise,lintegral_map hm' matrix_continuous.measurable]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine lintegral_congr fun z => ?_
    simp only [erase,matrix_sub,matrix_outer]
    exact hi _ _
  · refine lintegral_congr fun x => ?_
    have hg : Measurable (fun Z : Mat I J => f x Z) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hm'' : Measurable (fun z : V (I × J) => f x (matrix z)) :=
      hg.comp matrix_continuous.measurable
    rw [lintegral_map hm'' (erase_continuous q).measurable,
      lintegral_map hg matrix_continuous.measurable]
    refine lintegral_congr fun z => ?_
    simp only [erase,matrix_sub,matrix_outer]
    exact (hi _ _).symm

end GraphClustering.Probe
end
