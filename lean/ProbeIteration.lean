module

public import ProbeProcess

/-! Iteration of conditional exponential bounds with an arbitrary observation history. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}

variable {m : ℕ} (d : Trial n p) {g : StepFn n p}

def Cost (d : Trial n p) (i : ℕ) (g : Hist n p → Hist n p → ℝ) (a : ℝ) :=
  ∀ s, Ready i s → (∫⁻ x, ∫⁻ y, ex (g s (draw d.K d.X i s x y))
    ∂stdGaussian (E p) ∂stdGaussian (E n)) ≤ ex a

theorem Trial.weighted {F : Hist n p → ℝ} (hF : Measurable F)
    {G : Hist n p → Hist n p → ℝ} (hG : Measurable (Function.uncurry G))
    (hi : i < n) (hj : i < p) {a : ℝ} (hc : Cost d i G a) :
    (∫⁻ z, ex (F (d.state i z) + G (d.state i z) (d.state (i+1) z)) ∂d.law) ≤
      ex a * ∫⁻ z, ex (F (d.state i z)) ∂d.law := by
  have hf : Measurable (Function.uncurry (fun s t => ex (F s + G s t))) :=
    mex ((hF.comp measurable_fst).add hG)
  rw [d.step i _ hf hi hj,← lintegral_const_mul' _ _ (ex_finite a)]
  apply lintegral_mono_ae
  filter_upwards [d.start_unit] with z hz
  simp only [ex_mul]
  simp_rw [lintegral_const_mul' _ _ (ex_finite _)]
  rw [mul_comm (ex a)]
  exact mul_le_mul_right (hc _ (run_ready _ _ hz hi.le hj)) _

def pastSum (i : ℕ) (g : StepFn n p) (s : Hist n p) :=
  ∑ k ∈ range i, g k (past k s) (past (k+1) s)

theorem mpastSum (hg : StepMeasurable g) (i : ℕ) : Measurable (pastSum i g) := by
  exact Finset.measurable_sum _ fun k _ => (hg k).comp ((mpast k).prodMk (mpast (k+1)))

theorem Trial.past_eq (g : StepFn n p) (i : ℕ) (z : Sample n p) :
    pastSum i g (d.state i z) = ∑ k ∈ range i, d.value g k z := by
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  simp only [Trial.state,Trial.value,past_prefix _ _ _ h.le,past_prefix _ _ _ h]

theorem Trial.exp_bound (hg : StepMeasurable g) (hn : m ≤ n) (hp : m ≤ p)
    (c : ℕ → ℝ) (hc : ∀ i < m, Cost d i (g i) (c i)) :
    (∫⁻ z, ex (∑ k ∈ range m, d.value g k z) ∂d.law) ≤ ex (∑ k ∈ range m, c k) := by
  induction m with
  | zero => simp [ex_zero]
  | succ m ih =>
    simp only [sum_range_succ,← d.past_eq g m]
    rw [add_comm _ (c m),ex_mul]
    refine (d.weighted (mpastSum hg m) (hg m) hn hp (hc m (by omega))).trans ?_
    simp only [d.past_eq]
    exact mul_le_mul_right (ih (by omega) (by omega) (fun i hi => hc i (by omega))) _

theorem Trial.block_exp (hg : StepMeasurable g) (hn : m ≤ n) (hp : m ≤ p)
    {J : Finset ℕ} (hJ : J ⊆ range m) {a t : ℝ}
    (hc : ∀ i ∈ J, Cost d i (fun s w => t*g i s w) a) :
    (∫⁻ z, ex (t * ∑ k ∈ J, d.value g k z) ∂d.law) ≤ ex (J.card * a) := by
  let u : StepFn n p := fun k s w => if k ∈ J then t*g k s w else 0
  have hu : StepMeasurable u := by
    intro k
    by_cases h : k ∈ J
    · simp only [u,ite_eq_left h]
      exact (measurable_const (a := t)).mul (hg k)
    · simp only [u,ite_eq_right h]
      exact measurable_const
  have hh : ∀ k < m, Cost d k (u k) (if k ∈ J then a else 0) := by
    intro k _
    by_cases h : k ∈ J
    · simpa only [u,ite_eq_left h] using hc k h
    · intro _ _
      simp [u,h,ex_zero]
  have e : (range m).filter (· ∈ J) = J := by
    ext k
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hJ h,h⟩⟩
  have h := d.exp_bound hu hn hp _ hh
  simpa only [Trial.value,u,← sum_filter,e,← mul_sum,sum_const,nsmul_eq_mul] using h

theorem Trial.block_tail (hg : StepMeasurable g) (hn : m ≤ n) (hp : m ≤ p)
    {J : Finset ℕ} (hJ : J ⊆ range m) {a b c t : ℝ} (ht : 0 < t)
    (hc : ∀ u : ℝ, |u| = t → ∀ i ∈ J, Cost d i (fun s w => u*g i s w) a)
    (hb : J.card * a - t*b ≤ c) :
    d.law {z | b ≤ |∑ k ∈ J, d.value g k z|} ≤ 2 * ex c :=
  ex_abs_tail (Finset.measurable_sum _ fun k _ => d.mvalue hg k) ht
    (fun _ h => d.block_exp hg hn hp hJ (hc _ h)) hb

end GraphClustering.Probe
end
