module

public import ProbeGood
public import ProbeCross

/-! Simultaneous control through the last query pair, including any step
which could first violate an auxiliary bound. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (d : Regime n p)


def massOf (P : Prop) : ℝ≥0∞ := if P then 1 else 0

theorem int_massOf {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Ω → Prop) (h : MeasurableSet {z | P z}) :
    (∫⁻ x, massOf (P x) ∂μ) = μ {x | P x} := by
  rw [← lintegral_indicator_one h]
  apply lintegral_congr
  intro x
  by_cases hx : P x <;> simp [Set.indicator,massOf,hx]

theorem meas_bad (i : ℕ) (s : Hist n p) (P : Hist n p → Hist n p → Prop)
    (hm : MeasurableSet {z : Hist n p × Hist n p | P z.1 z.2})
    {Ω : Type} [MeasurableSpace Ω] {x : Ω → E n} {y : Ω → E p}
    (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {u | ¬ P s (spikeDraw d.a d.K i s (x u) (y u))} := by
  have hh : Measurable (fun u => (s,spikeDraw d.a d.K i s (x u) (y u))) :=
    (measurable_const (a := s)).prodMk
      (mdraw (measurable_const (a := d.K)) (measurable_const (a := d.a.mat))
        (measurable_const (a := s)) hx hy i)
  exact (hm.preimage hh).compl

theorem bad_bound (i : ℕ) (hi : i < d.m) (s : Hist n p) (hs : Ready i s) :
    (∫⁻ x, ∫⁻ y, massOf (Active d i s ∧ ¬Good d i s (spikeDraw d.a d.K i s x y))
      ∂stdGaussian (E p) ∂stdGaussian (E n)) ≤ 11*ex (failPower d) := by
  by_cases h : Active d i s
  · let C := fun x => ¬ ColOK d i s (spikeDraw d.a d.K i s x 0)
    let R := fun x y => ¬ RowOK d i s (spikeDraw d.a d.K i s x y)
    have hc : MeasurableSet {x | C x} :=
      meas_bad d i s (ColOK d i) (mcolOK d i) measurable_id (measurable_const (a := (0:E p)))
    have hr (x) : MeasurableSet {y | R x y} :=
      meas_bad d i s (RowOK d i) (mrowOK d i) (measurable_const (a := x)) measurable_id
    have he (x) : (∫⁻ y, massOf (Active d i s ∧ ¬Good d i s (spikeDraw d.a d.K i s x y))
        ∂stdGaussian (E p)) ≤ massOf (C x) + 4 * ex (failPower d) := by
      by_cases hx : C x
      · refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) (fun y => ?_)).trans ?_
        · unfold massOf; split <;> simp
        · simp [massOf,hx]
      · have hc' : ColOK d i s (spikeDraw d.a d.K i s x 0) := not_not.mp hx
        refine (le_trans (b := (∫⁻ y, massOf (R x y) ∂stdGaussian (E p))) ?_ ?_)
        · apply lintegral_mono
          intro y
          simp only [Good,h,(colOK_indep d i s x y).mpr hc',true_and,R,le_refl]
        · rw [int_massOf _ _ (hr x)]
          exact (row_fail d i s hs hi x).trans (le_add_of_nonneg_left bot_le)
    refine (lintegral_mono he).trans ?_
    have hm : Measurable (fun x => massOf (C x)) := Measurable.ite hc measurable_const measurable_const
    rw [lintegral_add_left hm,int_massOf _ _ hc,lintegral_const,measure_univ,mul_one]
    exact (add_le_add_left (col_fail d i s hs hi h) _).trans (by ring_nf; exact le_rfl)
  · simp [h,massOf]

def Bad (i : ℕ) (s z : Hist n p) := Active d i s ∧ ¬ Good d i s z

theorem mbad (i : ℕ) : MeasurableSet {w : Hist n p × Hist n p | Bad d i w.1 w.2} :=
  (mactive d measurable_fst i).inter (mgood d i).compl

theorem step_fail (e : Start p) (hi : i < d.m) :
    (trial d e).law {z | Bad d i ((trial d e).state i z) ((trial d e).state (i+1) z)} ≤
      11*ex (failPower d) := by
  let t := trial d e
  let f := fun s z => massOf (Bad d i s z)
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (mbad d i) measurable_const measurable_const
  have hm : MeasurableSet {z | Bad d i (t.state i z) (t.state (i+1) z)} :=
    (mbad d i).preimage ((t.mstate _).prodMk (t.mstate _))
  rw [← int_massOf _ _ hm]
  refine (t.step i f hf (hi.trans d.nbig) (hi.trans d.pbig)).trans_le ?_
  refine (lintegral_mono_ae (g := fun _ => 11*ex (failPower d)) ?_).trans
    (by rw [lintegral_const,measure_univ,mul_one])
  filter_upwards [t.start_unit] with z hz
  have hs : Ready i (t.state i z) := run_ready _ _ hz (hi.trans d.nbig).le (hi.trans d.pbig)
  exact bad_bound d i hi _ hs

def Successful (e : Start p) (z : Sample n p) : Prop :=
  (∀ i < d.m, ¬ Bad d i ((trial d e).state i z) ((trial d e).state (i+1) z)) ∧
    crossSum d e z < d.κ*d.r

theorem success_bound (e : Start p) :
    (trial d e).law {z | ¬ Successful d e z} ≤
      d.m * (11*ex (failPower d)) + ex (-crossRate d.L d.D d.κ*n*d.r^2) := by
  apply fail_and
  · let B := fun i => {z | Bad d i ((trial d e).state i z) ((trial d e).state (i+1) z)}
    refine (measure_mono (t := ⋃ i ∈ range d.m, B i) ?_).trans ?_
    · intro z hz
      simp only [Set.mem_ofPred_eq,not_forall,not_not,exists_prop] at hz
      obtain ⟨i,hi,h⟩ := hz
      exact Set.mem_iUnion₂_of_mem (mem_range.mpr hi) h
    · refine (measure_biUnion_finset_le _ _).trans ?_
      simpa only [sum_const,card_range,nsmul_eq_mul] using
        (sum_le_sum (s := range d.m) (fun i hi => step_fail d e (mem_range.mp hi)))
  · simpa only [not_lt] using cross_tail d e

end GraphClustering.Probe
end
