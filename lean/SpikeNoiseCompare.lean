module

public import SpikeNoiseDeterministic
public import SpikeNoiseGaussian

/-! Slepian comparison after adding either sign of a scalar Gaussian to equalize variances. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.Spike

open GraphClustering.Probe InnerProductSpace ContinuousLinearMap

variable {n p : ℕ} {ι : Type} [Fintype ι] {s L ε t : ℝ}

structure Index (n p : ℕ) where
  x : E n
  y : E p
  hx : ‖x‖ = 1
  hy : ‖y‖ = 1

theorem covariance_order (a b : E n) (x y : E p) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {d : ℝ} (hd : d^2 = 1) :
    ⟪‖a‖ • x,‖b‖ • y⟫ + ⟪a,b⟫ ≤ ⟪outer a x,outer b y⟫ +
      ⟪d*‖a‖,d*‖b‖⟫ := by
  rw [real_inner_smul_left,real_inner_smul_right,outer_pair,Real.inner_apply]
  have h := real_inner_le_norm x y
  rw [hx,hy,one_mul] at h
  nlinarith only [mul_nonneg (sub_nonneg.mpr (real_inner_le_norm a b))
    (sub_nonneg.mpr h),congrArg (fun q : ℝ => q*‖a‖*‖b‖) hd]

theorem diagonal_equality (a : E n) (x : E p) (hx : ‖x‖ = 1)
    {d : ℝ} (hd : d^2 = 1) :
    ⟪‖a‖ • x,‖a‖ • x⟫ + ⟪a,a⟫ = ⟪outer a x,outer a x⟫ +
      ⟪d*‖a‖,d*‖a‖⟫ := by
  rw [real_inner_smul_left,real_inner_smul_right,outer_pair,Real.inner_apply,
    real_inner_self_eq_norm_sq,hx,one_pow,← sq,mul_pow,hd]
  ring

abbrev Entries (n p : ℕ) := V (Fin n × Fin p)

def enlarged (f : ι → Index n p) (J : Op n) (d t : ℝ) : Set (Entries n p × ℝ) :=
  {w | ∃ i, t < pairFamily (fun j => outer (J (f j).x) (f j).y)
    (fun j => d*‖J (f j).x‖) w i}

def comparison (C : Op n) (p : ℕ) (s t : ℝ) : Set (E p × E n) :=
  {w | t < √(‖w.1‖^2/s + ⟪w.2,C w.2⟫)}

theorem enlarged_tail (b : OrthonormalBasis (Fin n) ℝ (E n)) {C J : Op n}
    {c : Fin n → ℝ} (hs : 0 < s) (hc : ∀ i, 0 ≤ c i) (hC : Diagonal C b c)
    (hJ : Diagonal J b (fun i => √(c i/(1+s*c i)))) (f : ι → Index n p)
    {d : ℝ} (hd : d^2 = 1) (t : ℝ) :
    ((stdGaussian (Entries n p)).prod (stdGaussian ℝ)).real (enlarged f J d t) ≤
      ((stdGaussian (E p)).prod (stdGaussian (E n))).real (comparison C p s t) := by
  have he := pair_tail (fun i => ‖J (f i).x‖ • (f i).y) (fun i => J (f i).x)
    (fun i => outer (J (f i).x) (f i).y) (fun i => d*‖J (f i).x‖)
    (fun i => diagonal_equality _ _ (f i).hy hd)
    (fun i j => covariance_order _ _ _ _ (f i).hy (f j).hy hd) t
  refine he.trans (measureReal_mono ?_)
  rintro w ⟨i,hi⟩
  exact hi.trans_le (gaussian_budget b hs hc hC hJ (f i).hx (f i).hy w.1 w.2)

def high (J : Op n) (t : ℝ) (i : Index n p) : Set (Entries n p) :=
  {z | t < ⟪matrix z i.y,J i.x⟫}

theorem high_open (J : Op n) (t : ℝ) (i : Index n p) : IsOpen (high J t i) :=
  isOpen_lt continuous_const
    ((matrix_continuous.clm_apply continuous_const).inner continuous_const)

theorem finite_tail (b : OrthonormalBasis (Fin n) ℝ (E n)) {C J : Op n}
    {c : Fin n → ℝ} (hs : 0 < s) (hc : ∀ i, 0 ≤ c i) (hC : Diagonal C b c)
    (hJ : Diagonal J b (fun i => √(c i/(1+s*c i)))) (f : ι → Index n p) (t : ℝ) :
    (stdGaussian (Entries n p)).real (⋃ i, high J t (f i)) ≤
      2 * ((stdGaussian (E p)).prod (stdGaussian (E n))).real (comparison C p s t) := by
  let μ := stdGaussian (Entries n p)
  let ν := stdGaussian ℝ
  have hm : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have ho : IsOpen (⋃ i, high J t (f i)) := isOpen_iUnion fun i => high_open _ _ _
  rw [← hm.measureReal_preimage ho.measurableSet.nullMeasurableSet,two_mul]
  refine le_trans (measureReal_mono ?_ (s₂ := enlarged f J 1 t ∪ enlarged f J (-1) t))
    ((measureReal_union_le _ _).trans (add_le_add
      (enlarged_tail b hs hc hC hJ f (by norm_num) t)
      (enlarged_tail b hs hc hC hJ f (by norm_num) t)))
  rintro ⟨z,h⟩ hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  change t < ⟪matrix z (f i).y,J (f i).x⟫ at hi
  rw [matrix_pair,real_inner_comm] at hi
  rcases le_total 0 h with hh | hh
  · left
    refine ⟨i,hi.trans_le ?_⟩
    unfold pairFamily
    apply le_add_of_nonneg_right
    rw [Real.inner_apply]
    exact mul_nonneg (by simp) hh
  right
  refine ⟨i,hi.trans_le ?_⟩
  unfold pairFamily
  apply le_add_of_nonneg_right
  rw [Real.inner_apply]
  exact mul_nonneg_of_nonpos_of_nonpos (by simp) hh

end GraphClustering.Spike
end
