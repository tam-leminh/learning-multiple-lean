module

public import ThreeDeviation
public import ProbeZeta

/-! One restriction for each law, measurable in the latent loadings and direction. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Three

variable {n p : ℕ}
variable (r : Rows n) (θ ϕ : Law)
variable {K η : ℝ} {z : E n} {w : E p}


def blockError (x : E n) (k : GroupIndex) :=
  (∑ i ∈ r.part k, x i ^ 2) - θ.q k * (r.part k).card

def Typical (K : ℝ) (x : E n) := ∀ k, |blockError r θ x k| ≤ 2*K*√n
def Radial (K : ℝ) (w : E p) := |‖w‖^2-p| ≤ K*√p

def Keep (K : ℝ) (w : E p) (z : E n) :=
  Radial K w ∧ Typical r θ K (scaleRows r θ z)

def base (p n : ℕ) := (stdGaussian (E p)).prod (stdGaussian (E n))

instance base_prob : IsProbabilityMeasure (base p n) := by unfold base; infer_instance

theorem block_eq (z : E n) (k : GroupIndex) :
    blockError r θ (scaleRows r θ z) k = θ.q k * deviation (r.part k) z := by
  rw [blockError,deviation,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun i hi => by rw [scale_sq,(mem_filter.mp hi).2]

theorem mkeep {Ω : Type} [MeasurableSpace Ω] {g : Ω → E p} {x : Ω → E n}
    (hg : Measurable g) (hx : Measurable x) (K : ℝ) :
    MeasurableSet {a | Keep r θ K (g a) (x a)} := by
  simp only [Keep,Radial,Typical,Set.ofPred_forall,Set.ofPred_and,← Real.norm_eq_abs,block_eq]
  apply MeasurableSet.inter
  · exact measurableSet_le ((hg.norm.pow_const 2).sub measurable_const).norm measurable_const
  · exact MeasurableSet.iInter fun k => measurableSet_le
      ((measurable_const (a := θ.q k)).mul ((mdeviation (r.part k)).comp hx)).norm
      measurable_const

theorem norm_dev (w : E p) : ‖w‖^2-p = deviation univ w := by
  simp [deviation,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

theorem drop_row (hk : 0 < K) (hn : 0 < n) (hs : K ≤ √n) :
    stdGaussian (E n) {z | ¬ Typical r θ K (scaleRows r θ z)} ≤ 6*ex (-K^2/16) := by
  let s := fun k => {z : E n | K*√n ≤ |deviation (r.part k) z|}
  refine (measure_mono (t := ⋃ k, s k) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  · intro z h
    by_contra he
    apply h
    intro k
    have h' : |deviation (r.part k) z| ≤ K*√n :=
      le_of_not_gt fun h' => he (Set.mem_iUnion.mpr ⟨k,h'.le⟩)
    rw [block_eq,abs_mul,abs_of_nonneg (θ.lower k),mul_assoc]
    exact mul_le_mul (θ.upper k) h' (abs_nonneg _) (by norm_num)
  · refine (sum_le_sum (fun k _ => deviation_tail (r.part k) hn hk hs)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

theorem drop_bound (hk : 0 < K) (hn : 0 < n) (hp : 0 < p) (hs : K ≤ √n) (ht : K ≤ √p) :
    base p n {x | ¬ Keep r θ K x.1 x.2} ≤ 8*ex (-K^2/16) := by
  let a := {w : E p | K*√p ≤ |deviation univ w|}
  let b := {z : E n | ¬ Typical r θ K (scaleRows r θ z)}
  refine (measure_mono (t := a ×ˢ Set.univ ∪ Set.univ ×ˢ b) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · rintro ⟨w,z⟩ h
    by_cases hb : z ∈ b
    · exact Or.inr ⟨Set.mem_univ _,hb⟩
    · refine Or.inl ⟨?_,Set.mem_univ _⟩
      change K*√p ≤ |deviation univ w|
      rw [← norm_dev]
      exact le_of_not_gt fun hw => h ⟨hw.le,not_not.mp hb⟩
  · rw [base,Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul]
    exact (add_le_add (deviation_tail univ hp hk ht) (drop_row r θ hk hn hs)).trans_eq (by ring)

theorem keep_prob (he : 0 < η) (he' : η < 1) (hn : 0 < n) (hp : 0 < p)
    (hs : margin η ≤ √n) (ht : margin η ≤ √p) :
    ENNReal.ofReal (1-η) ≤ base p n {x | Keep r θ (margin η) x.1 x.2} := by
  have h := (drop_bound r θ (margin_positive he he') hn hp hs ht).trans_eq (margin_cost he he')
  let S := {x : E p × E n | Keep r θ (margin η) x.1 x.2}
  have hm : MeasurableSet S := mkeep r θ measurable_fst measurable_snd _
  change base p n Sᶜ ≤ _ at h
  rw [measure_compl hm (measure_ne_top _ _),measure_univ,tsub_le_iff_right] at h
  rw [ENNReal.ofReal_sub _ he.le,ENNReal.ofReal_one,tsub_le_iff_left]
  exact h

theorem Radial.size (hw : Radial K w) (hk : K ≤ √p) : ‖w‖ ≤ 2*√p := by
  have h := (abs_le.mp hw).2
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ p by positivity),Real.sqrt_nonneg (p:ℝ),norm_nonneg w]

theorem Radial.sq (hw : Radial K w) (hp : 0 < p) :
    |‖U w‖^2 - 1| ≤ K/√p := by
  have hp' : (0:ℝ) < p := by positivity
  rw [U,scaled_sq,div_sub_one hp'.ne',abs_div,abs_of_pos hp']
  refine (div_le_div_of_nonneg_right hw hp'.le).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp'.le]

end GraphClustering.Three
end
