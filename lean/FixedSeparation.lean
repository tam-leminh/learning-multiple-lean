module

public import LocalMatrix
public import FixedConditional

/-! Choose a finite cycle cutoff before taking the sample-size limit.
The horizon index m here is a tuning parameter for one network. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open GraphClustering.Degree
open scoped Topology Classical

namespace GraphClustering.LocalLaw

open GraphClustering.Cycle GraphClustering.PairTest

variable {ℓ n p : ℕ}

theorem fixed_measurable_score (m : ℕ) (H : Path.Mat n) :
    Measurable fun y : Entries n p => cycleScore m H (noiseMatrix y) := by
  apply Continuous.measurable
  unfold cycleScore cycle wick
  apply continuous_finsetSum
  intro k _
  apply Continuous.div_const
  apply Continuous.div_const
  apply continuous_finsetSum
  intro d _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact (Polynomial.continuous_aeval _).comp (continuous_apply i)

def fixedRule (n p ℓ m : ℕ) (s : Finset Atom) (w : Atom → ℝ) :
    Rule (Observation n p ℓ) where
  normalized := Set.univ
  measurable_normalized := MeasurableSet.univ
  score o := cycleScore m (localMatrix s w o.1.1) (noiseMatrix o.2)
  measurable_score := measurable_from_prod_countable_right fun a =>
    fixed_measurable_score (p:=p) m (localMatrix s w a.1)

theorem fixedRule_aux (m : ℕ) (s : Finset Atom) (w : Atom → ℝ)
    (g : Graph n) (u u' : Fin n → Fin ℓ) (y : Entries n p) :
    ((g,u),y) ∈ (fixedRule n p ℓ m s w).accept m ↔
    ((g,u'),y) ∈ (fixedRule n p ℓ m s w).accept m := Iff.rfl

private theorem mean_one (m : ℕ) :
    weightedMean (testM m) (fun _ => 1) 1 = testTime m := by
  simp [weightedMean, testTime, testM, cycleTime]

private theorem mean_increasing (M : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    weightedMean M (fun _ => 1) x ≤ weightedMean M (fun _ => 1) y :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _) (by positivity)

structure Separation (m : ℕ) (r ε : ℝ) : Prop where
  time : 1 ≤ testTime m
  pos : 0 < ε
  small : ε ≤ 1
  variance : ∀ x : ℝ, 0 ≤ x → x ≤ 1 + ε →
    weightedMean (testM m) (fun _ => 1) x ≤ 2 * testTime m
  first : ∀ x : ℝ, |x - 1| ≤ 5 * ε → testTime m / 2 + testTime m / 3 ≤ scoreMean m x
  second : ∀ x : ℝ, |x - r| ≤ 5 * ε → scoreMean m x ≤ testTime m / 2 - testTime m / 3

theorem choose_cutoff {r ξ : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hξ : 0 < ξ) :
    ∃ (m : ℕ) (ε : ℝ), Separation m r ε ∧ 18 * 2 / testTime m ≤ ξ / 2 := by
  have hc := (testTime_tendsto.const_div_atTop (18*2)).eventually
    (ge_mem_nhds (half_pos hξ))
  obtain ⟨m, ⟨⟨hsep,hc'⟩,ht⟩,hm⟩ := (((score_separation hr hr' zero_lt_one).and hc).and
    (testTime_tendsto.eventually (eventually_ge_atTop 1)) |>.and
      (eventually_gt_atTop 0)).exists
  let f := weightedMean (testM m) (fun _ => 1)
  have hcont : Continuous f := by unfold f weightedMean; fun_prop
  have hlim : Tendsto f (𝓝 1) (𝓝 (testTime m)) := by
    rw [← mean_one m]
    exact hcont.continuousAt
  have hf := hlim.eventually (ge_mem_nhds (show testTime m < 2 * testTime m by linarith))
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp hf
  let ε := min 1 (min (d/2) ((m:ℝ)^(-(1:ℝ)/3)/5))
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : ε ≤ 1 := min_le_left _ _
  have ⟨h1, h2⟩ := le_min_iff.mp (show ε ≤ min (d/2) ((m:ℝ)^(-(1:ℝ)/3)/5)
    from min_le_right _ _)
  have h3 : 5 * ε ≤ 1 * (m:ℝ)^(-(1:ℝ)/3) := by linarith
  refine ⟨m, ε, ⟨ht,hε,hsmall, ?_, fun x hx => (hsep x).1 (hx.trans h3),
    fun x hx => (hsep x).2 (hx.trans h3)⟩, hc'⟩
  intro x hx hx'
  refine (mean_increasing _ hx hx').trans (hball ?_)
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
  linarith

theorem conditional_signal_close {ν ε r a : ℝ} {H : Path.Mat n} {v : Vertex n ℓ}
    {w : Fin p → ℝ} {M : ℕ} (hc : ε ≤ 1) (hr : |r| ≤ 1) (ha : |a-r| < ε)
    (hx : |ν * Path.form H (loadingVector v) - a| ≤ ε)
    (hw : w ∈ fixedDirection M n p ε) :
    |Cycle.signal H ν (loadingVector v) (unitDirection w) - r| ≤ 5 * ε := by
  let q := unitDirection w ⬝ᵥ unitDirection w
  have hq : |q - 1| ≤ ε := by rw [show q = _ from direction_inner w]; exact hw.1
  have hq' : |q| ≤ 2 := by
    have h := abs_le.mp (hq.trans hc)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let b := ν * Path.form H (loadingVector v)
  have hbr : |b - r| ≤ ε + ε := (abs_sub_le b a r).trans (add_le_add hx ha.le)
  change |b * q - r| ≤ _
  rw [show b * q - r = (b - r) * q + r * (q - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hbr hq' (abs_nonneg _) ((abs_nonneg _).trans hbr))
    (mul_le_mul hr hq (abs_nonneg _) zero_le_one)).trans_eq (by ring)


end GraphClustering.LocalLaw
end
