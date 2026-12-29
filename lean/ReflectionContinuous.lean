module

public import ReflectionJoint

/-! The difference of independent Brownian maxima has no atoms and has a continuous CDF. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


theorem folded_null (ht : 0 < t) : NullSingletonClass (folded t) := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
  refine ⟨fun a => ?_⟩
  rw [folded,Measure.map_apply continuous_abs.measurable (measurableSet_singleton a)]
  apply measure_mono_null (t := ({a,-a} : Set ℝ))
  · intro x hx
    have hx' : |x| = a := hx
    exact (abs_eq ((abs_nonneg _).trans_eq hx')).mp hx'
  · exact ((Set.finite_singleton (-a)).insert a).measure_zero _

def difference (W : ℝ≥0 → Ω → ℝ) (s T : ℝ≥0) (ω : Ω) :=
  before W s ω - after W s T ω

def diffLaw (s t : ℝ≥0) := ((folded s).prod (folded t)).map (fun z => z.1 - z.2)

theorem diff_law (h : IsBrownianReal W P) (hs : 0 < s) (hst : s < T) :
    HasLaw (difference W s T) (diffLaw s (T-s)) P := by
  have hh := centered_maxima h hs hst
  have hm : HasLaw (fun z : ℝ × ℝ => z.1 - z.2) (diffLaw s (T-s))
      ((folded s).prod (folded (T-s))) :=
    ⟨(measurable_fst.sub measurable_snd).aemeasurable,rfl⟩
  exact (hm.comp hh).congr (Eventually.of_forall fun ω => by simp [difference])

theorem diff_null (s : ℝ≥0) (ht : 0 < t) : NullSingletonClass (diffLaw s t) := by
  let _ := folded_null ht
  refine ⟨fun a => ?_⟩
  have hm : Measurable (fun z : ℝ × ℝ => z.1 - z.2) := measurable_fst.sub measurable_snd
  rw [diffLaw,Measure.map_apply hm (measurableSet_singleton _),
    Measure.prod_apply ((measurableSet_singleton _).preimage hm)]
  have he (x : ℝ) : Prod.mk x ⁻¹' ((fun z : ℝ × ℝ => z.1 - z.2) ⁻¹' {a}) = {x-a} := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp only [he,measure_singleton,lintegral_zero]

theorem no_atom (h : IsBrownianReal W P) (hs : 0 < s) (hst : s < T) (a : ℝ) :
    P {ω | difference W s T ω = a} = 0 := by
  let _ := diff_null s (tsub_pos_of_lt hst)
  exact ((diff_law h hs hst).measure_eq (p := fun x => x = a)
    (measurableSet_singleton a)).trans (measure_singleton _)

theorem continuous_cdf [IsFiniteMeasure P] {Y : Ω → ℝ} (hm : AEMeasurable Y P)
    (h : ∀ a, P {ω | Y ω = a} = 0) :
    Continuous (fun a : ℝ => P.real {ω | Y ω ≤ a}) := by
  rw [continuous_iff_seqContinuous]
  intro u a hu
  have he : ∀ᵐ ω ∂P, Y ω ≠ a := measure_eq_zero_iff_ae_notMem.mp (h a)
  have hi : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Y ω ≤ u n ↔ Y ω ≤ a := by
    filter_upwards [he] with ω hω
    rcases lt_or_gt_of_ne hω with hlt|hgt
    · filter_upwards [hu.eventually_const_lt hlt] with n hn using iff_of_true hn.le hlt.le
    · filter_upwards [hu.eventually_lt_const hgt] with n hn using iff_of_false hn.not_ge hgt.not_ge
  have hp := measure_limit (A := fun n => {ω | Y ω ≤ u n}) (B := {ω | Y ω ≤ a})
    (fun _ => nullMeasurableSet_le hm aemeasurable_const)
    (nullMeasurableSet_le hm aemeasurable_const) hi
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp

theorem difference_continuous (h : IsBrownianReal W P) (hs : 0 < s) (hst : s < T) :
    Continuous (fun a : ℝ => P.real {ω | difference W s T ω ≤ a}) := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  exact continuous_cdf (diff_law h hs hst).aemeasurable (no_atom h hs hst)

end GraphClustering.Reflection
end
