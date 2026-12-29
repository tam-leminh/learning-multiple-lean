module

public import TrialTail
public import ThreeKeep
public import ProbeShort

/-! Normalized Gaussian starts cost an exponentially small exceptional event. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

variable {d : Regime n p} {b ψ c : ℝ}

theorem start_measurable : Measurable (start (p := p)) := by
  have h := (normalize_measurable (n := p) 0).comp
    ((measurable_const (a := (0 : ℕ → E p))).prodMk (measurable_id (α := E p)))
  change Measurable (fun x : E p => start x)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, start, id_eq] using h

theorem start_unit (hp : 0 < p) (x : E p) : ‖start x‖ = 1 :=
  (normalize_spec (w := 0) (x := x) ⟨by simp,by simp⟩ hp (by simp [free])).2

def sphere (hp : 0 < p) : Start p where
  ρ := (stdGaussian (E p)).map start
  prob := (Measure.isProbabilityMeasure_map_iff start_measurable.aemeasurable).mpr inferInstance
  unit := (ae_map_iff start_measurable.aemeasurable
    (measurableSet_eq_fun measurable_id.norm measurable_const)).mpr
      (Eventually.of_forall (start_unit hp))

theorem normalized_law (hp : 0 < p) :
    MeasurePreserving (fun z : Sample n p => (start z.1,z.2))
      (law n p) (sample n (sphere hp)) :=
  (show MeasurePreserving start (stdGaussian (E p)) (sphere hp).ρ from
    ⟨start_measurable,rfl⟩).prod (MeasurePreserving.id _)

theorem radial_small (h : Rates d b ψ c) :
    stdGaussian (E p) {x | ‖x‖ < √p/2} ≤ 2 * tail d c := by
  have hp : (0:ℝ) < p := by exact_mod_cast d.ppos
  have hv := Real.sqrt_pos.mpr hp
  have hs := Real.sq_sqrt hp.le
  refine le_trans (measure_mono ?_)
    ((Three.deviation_tail univ d.ppos (half_pos hv) (by linarith)).trans
      (mul_le_mul_right (ex_mono ?_) _))
  · intro x hx
    change (√p/2)*√p ≤ |Three.deviation univ x|
    rw [← Three.norm_dev]
    refine le_trans ?_ (neg_le_abs _)
    change ‖x‖ < √p/2 at hx
    nlinarith [norm_nonneg x]
  · linarith only [hs,h.radial]

theorem linear_small (h : Rates d b ψ c) :
    stdGaussian (E p) {x | b*d.r*√p/40 ≤ |⟪d.a.t,x⟫|} ≤ 2 * tail d c := by
  have hp : (0:ℝ) < p := by exact_mod_cast d.ppos
  have hs := Real.sq_sqrt hp.le
  have hb := h.pos
  have hr := d.rpos
  let t := b*d.r*√p/80
  have ht : 0 < t := by unfold t; positivity
  refine ex_abs_tail (minner measurable_const measurable_id) ht (a := t^2) ?_ ?_
  · intro u hu
    have h₁ := linear_mgf d.a.t u
    rwa [d.unit,one_pow,mul_one,← sq_abs u,hu] at h₁
  · unfold t
    linarith only [h.linear,congrArg (fun z => b^2*d.r^2*z) hs]

theorem start_small (h : Rates d b ψ c) :
    (trial d (sphere d.ppos)).law {z | ¬ |alignAt d (sphere d.ppos) 0 z| < b/20*d.r}
        ≤ 4 * tail d c := by
  have hp : (0:ℝ) < p := by exact_mod_cast d.ppos
  have hb := h.pos
  have hr := d.rpos
  have hf : MeasurePreserving Prod.fst (trial d (sphere d.ppos)).law (sphere d.ppos).ρ :=
    measurePreserving_fst
  let E := {x : E p | ¬ |⟪d.a.t,x⟫| < b/20*d.r}
  have he : MeasurableSet E := by
    simp only [E,← Real.norm_eq_abs]
    exact (measurableSet_lt (minner (measurable_const (a := d.a.t)) measurable_id).norm
      measurable_const).compl
  simp_rw [align_zero]
  change (trial d (sphere d.ppos)).law (Prod.fst ⁻¹' E) ≤ _
  rw [hf.measure_preimage he.nullMeasurableSet,sphere,Measure.map_apply start_measurable he]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (radial_small h) (linear_small h)).trans_eq (by ring)))
  intro x hx
  by_cases hu : ‖x‖ < √p/2
  · exact Or.inl hu
  right
  have hu' := le_of_not_gt hu
  have hpos : 0 < ‖x‖ := (show 0 < √p/2 by positivity).trans_le hu'
  change ¬ |⟪d.a.t,start x⟫| < b/20*d.r at hx
  rw [start,normalize_eq (norm_ne_zero_iff.mp hpos.ne'),real_inner_smul_right,
    abs_mul,abs_inv,abs_of_pos hpos,not_lt,le_inv_mul_iff₀ hpos] at hx
  exact le_trans (le_of_eq (by ring : b*d.r*√p/40 = (√p/2)*(b/20*d.r)))
    ((mul_le_mul_of_nonneg_right hu' (by positivity)).trans hx)

end GraphClustering.TrialSearch
end
