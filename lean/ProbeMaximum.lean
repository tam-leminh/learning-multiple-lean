module

public import Lemma26

/-! Exponential maximal inequality for adaptive steps, stopped at first crossing. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {m : ℕ} (d : Trial n p) {g : StepFn n p} {B a c t : ℝ}


def Unhit (g : StepFn n p) (B : ℝ) (i : ℕ) (s : Hist n p) :=
  ∀ j ≤ i, |pastSum j g (past j s)| < B

def untilHit (g : StepFn n p) (B : ℝ) : StepFn n p :=
  fun i s w => if Unhit g B i s then g i s w else 0

theorem muntilHit (hg : StepMeasurable g) (B : ℝ) : StepMeasurable (untilHit g B) := by
  intro i
  have h : MeasurableSet {x : Hist n p × Hist n p | Unhit g B i x.1} := by
    simp only [Unhit,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    simp_rw [← Real.norm_eq_abs]
    exact measurableSet_lt ((mpastSum hg j).comp ((mpast j).comp measurable_fst)).norm
      measurable_const
  exact Measurable.ite h (hg i) measurable_const

theorem Trial.unhit (z : Sample n p) (i : ℕ) :
    Unhit g B i (d.state i z) ↔ ∀ j ≤ i, |∑ k ∈ range j, d.value g k z| < B := by
  unfold Unhit
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [show past j (d.state i z) = d.state j z from past_prefix _ _ _ hj,d.past_eq]

theorem Trial.first_cross (z : Sample n p)
    (h : ∃ j ≤ m, B ≤ |∑ k ∈ range j, d.value g k z|) :
    B ≤ |∑ k ∈ range m, d.value (untilHit g B) k z| := by
  let j := Nat.find h
  have hj : j ≤ m ∧ B ≤ |∑ k ∈ range j, d.value g k z| := Nat.find_spec h
  have small (i : ℕ) (hi : i < j) : Unhit g B i (d.state i z) := by
    apply (d.unhit z i).mpr
    intro k hk
    exact lt_of_not_ge fun h' => Nat.find_min h (hk.trans_lt hi) ⟨by omega,h'⟩
  have large (i : ℕ) (hi : j ≤ i) : ¬ Unhit g B i (d.state i z) :=
    fun h' => (hj.2.not_gt ((d.unhit z i).mp h' j hi))
  refine hj.2.trans_eq (congrArg abs ?_)
  refine Eq.trans ?_ (sum_subset (range_mono hj.1) ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [Trial.value,Trial.value,untilHit,ite_eq_left (small i (mem_range.mp hi))]
  · intro i _ hi
    rw [Trial.value,untilHit,ite_eq_right (large i (le_of_not_gt (mt mem_range.mpr hi)))]

theorem Trial.maximum (hg : StepMeasurable g) (hn : m ≤ n) (hp : m ≤ p) (ht : 0 < t)
    (ha : 0 ≤ a)
    (hc : ∀ u : ℝ, |u| = t → ∀ i < m, Cost d i (fun s w => u*g i s w) a)
    (hb : m * a - t*B ≤ c) :
    d.law {z | ∃ j ≤ m, B ≤ |∑ k ∈ range j, d.value g k z|} ≤ 2 * ex c := by
  refine (measure_mono (t := {z | B ≤ |∑ k ∈ range m, d.value (untilHit g B) k z|})
    (fun z h => d.first_cross (m := m) (B := B) (g := g) z h)).trans ?_
  refine d.block_tail (muntilHit hg B) hn hp (Subset.refl _) ht ?_ (a := a) (by simpa using hb)
  intro u hu i hi s hs
  by_cases h : Unhit g B i s
  · simpa only [untilHit,ite_eq_left h] using hc u hu i (mem_range.mp hi) s hs
  · simpa [untilHit,h] using ex_mono ha

def varCap (L : ℝ) := L^4 + L

theorem ζ_cost (w : Regime n p) (e : Start p) (hi : i < w.m) (t : ℝ) :
    Cost (trial w e) i (fun s z => t * ζ w i s z) (t^2 * (varCap w.L/n)) := by
  intro s hs
  have hp : i+1 < p := by have := w.pbig; omega
  let l := (√n)⁻¹ • noiseL w i s
  let r := (√p)⁻¹ • noiseR w i s
  change (∫⁻ x, ∫⁻ y, ex (t * ζ w i s (spikeDraw w.a w.K i s x y))
    ∂stdGaussian (E p) ∂stdGaussian (E n)) ≤ _
  simp only [ζ_draw w i s hs hp,mul_add,ex_mul]
  refine le_trans (b := ∫⁻ x, ex (t*⟪l,x⟫) * ex (t^2 * ‖r‖^2) ∂stdGaussian (E n)) ?_ ?_
  · refine lintegral_mono fun x => ?_
    rw [lintegral_const_mul' _ _ (ex_finite _)]
    exact mul_le_mul_right (linear_mgf r t) _
  · rw [lintegral_mul_const' _ _ (ex_finite _)]
    refine (mul_le_mul_left (linear_mgf l t) _).trans ?_
    rw [← ex_mul,← mul_add]
    exact ex_mono (mul_le_mul_of_nonneg_left (ζ_variance w i s hs hi).2 (sq_nonneg _))

def fluctuation (w : Regime n p) (e : Start p) (z : Sample n p) (j : ℕ) :=
  ∑ i ∈ range j, noiseAt w e i z

theorem fluctuation_bound (w : Regime n p) (e : Start p) (hB : 0 < B) :
    (trial w e).law {z | ∃ j ≤ w.m, B ≤ |fluctuation w e z j|} ≤
      2 * ex (-n*B^2 / (4*w.m*varCap w.L)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast w.npos
  have hm : (0:ℝ) < w.m := by exact_mod_cast w.mn
  have hl := w.Lpos
  have hv : 0 < varCap w.L := by unfold varCap; positivity
  let t := (n:ℝ)*B/(2*w.m*varCap w.L)
  have ht : 0 < t := by unfold t; positivity
  refine (trial w e).maximum (mζ w) w.nbig.le w.pbig.le ht
    (show 0 ≤ t^2 * (varCap w.L/n) by positivity) ?_ ?_
  · intro u hu i hi
    rw [← hu,sq_abs]
    exact ζ_cost w e hi u
  · unfold t
    apply le_of_eq
    field_simp
    ring

end GraphClustering.Probe
end
