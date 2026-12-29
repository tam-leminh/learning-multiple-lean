module

public import MatrixGeoPrior
public import InferenceLaws
public import InferenceEmpty
public import InferenceDiagonal

/-! Necessity in Proposition 6, including zero observations, arbitrary aspect sequences and
randomized estimators. Balanced partitions are required only at the sampled sizes. -/

@[expose] public section
noncomputable section
open Finset Real Filter MeasureTheory GraphClustering.Three GraphClustering.Interval GraphClustering.Inference GraphClustering.Replicate
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixGeo

variable {Θ : Type} [MeasurableSpace Θ] {μ : Measure Θ} {θ : Θ → Law}
variable {m n p d : ℕ} {b V : ℝ}

theorem tolerance_majorant (N : ℕ → ℕ) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ Tendsto w atTop (𝓝 0) ∧ ∀ k, ε k ≤ w (N k) := by
  let U (n k : ℕ) := if n ≤ N k then |ε k| else 0
  let V (n : ℕ) := ⨆ k, U n k
  obtain ⟨C, hC⟩ := he.abs.bddAbove_range
  have hb (n : ℕ) : BddAbove (Set.range (U n)) := by
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    unfold U
    split
    · exact (hC (Set.mem_range_self k)).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hv (n : ℕ) : 0 ≤ V n := by
    refine le_trans ?_ (le_ciSup (hb n) 0)
    unfold U
    split <;> positivity
  have ht : Tendsto V atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun δ hd => ?_
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp he (δ/2) (by positivity)
    refine ⟨(range K).sup N + 1, ?_⟩
    intro n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv n)]
    refine lt_of_le_of_lt (b := δ/2) (ciSup_le ?_) (by linarith)
    intro k
    unfold U
    split
    next hk =>
      have h : K ≤ k := by
        by_contra! h
        have hh : N k ≤ (range K).sup N := Finset.le_sup (mem_range.mpr h)
        omega
      simpa [Real.dist_eq] using (hK k h).le
    next => positivity
  refine ⟨fun n => V n + 1/((n:ℝ)+1), fun n => add_pos_of_nonneg_of_pos (hv n) (by positivity),
    by simpa using ht.add tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro k
  have h := le_ciSup (hb (N k)) k
  rw [show U (N k) k = |ε k| by simp [U]] at h
  exact (le_abs_self _).trans (h.trans (le_add_of_nonneg_right (by positivity)))

theorem view_kernel (hq : Measurable fun x => (θ x).q)
    (rows : Rows n) (m p : ℕ) :
    Measurable (fun x => groupView rows (θ x) m p) ∧
      ∀ x, IsProbabilityMeasure (groupView rows (θ x) m p) := by
  have hp := Few.matrix_process hq rows p 1
  exact ⟨mlaw hp m, prob_law hp m⟩

/-- The estimator can depend on the aspect ratio, sample count and group assignment. -/
def uniformBest (μ : Measure Θ) (θ : Θ → Law) (m : ℕ) (b : ℝ) (n : ℕ) (ε : ℝ) :=
  ⨆ p : ℕ, ⨆ _ : Probe.Side n p b, ⨆ rows : Rows n,
    best μ (fun x => groupView rows (θ x) m p) (matrixTarget θ) ε

theorem best_vanishes [IsProbabilityMeasure μ] (hmd : m < 2 * d)
    (hq : Measurable fun x => (θ x).q) (hp : MatrixPrior μ θ d V) (hb : 1 ≤ b)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) (he' : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => uniformBest μ θ m b n (ε n)) atTop (𝓝 0) := by
  by_cases hm : m = 0
  · subst m
    have ht : Tendsto (fun n => V * ε n) atTop (𝓝 0) := by simpa using he'.const_mul V
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (penalty_zero ht)
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [he'.eventually_le_const zero_lt_one] with n hen
    refine iSup_le fun p => iSup_le fun _ => iSup_le fun rows => ?_
    let _ := (view_kernel hq rows 0 p).2
    exact empty_best hp.prior (he n) hen
  let _ : NeZero m := ⟨hm⟩
  exact group_necessity hmd hq hp hb ε he he'

theorem sequence_vanishes [IsProbabilityMeasure μ] (hmd : m < 2 * d)
    (hq : Measurable fun x => (θ x).q) (hp : MatrixPrior μ θ d V) (hb : 1 ≤ b)
    {N : ℕ → ℕ} {ε : ℕ → ℝ} (hN : Tendsto N atTop atTop) (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => uniformBest μ θ m b (N k) (ε k)) atTop (𝓝 0) := by
  obtain ⟨w, hw, hw', hu⟩ := tolerance_majorant N he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((best_vanishes hmd hq hp hb w hw hw').comp hN) (fun _ => bot_le) ?_
  intro k
  refine iSup_mono fun p => iSup_mono fun _ => iSup_mono fun rows => iSup_mono fun f =>
    lintegral_mono fun x => measure_mono fun y hy => ?_
  exact le_trans hy (hu k)

theorem ae_failure [IsProbabilityMeasure μ] (hmd : m < 2 * d)
    (hq : Measurable fun x => (θ x).q) (hp : MatrixPrior μ θ d V) (hb : 1 ≤ b)
    {N P : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ k in atTop, Probe.Side (N k) (P k) b) (rows : ∀ k, Rows (N k))
    (f : ∀ k, Estimator (View Unit m (N k) (P k))) :
    ∀ᵐ x ∂μ, ¬∀ e : ℝ, 0 < e → Tendsto
      (fun k => chance (fun y => groupView (rows k) (θ y) m (P k)) (matrixTarget θ) e (f k) x)
        atTop (𝓝 1) := by
  let F := fun k e =>
    chance (fun y => groupView (rows k) (θ y) m (P k)) (matrixTarget θ) e (f k)
  have hm : ∀ᶠ k in atTop, ∀ e : ℝ, Measurable (F k e) := by
    refine Eventually.of_forall fun k => ?_
    have h := view_kernel hq (rows k) m (P k)
    let _ := h.2
    exact fun e => chance_meas h.1 hp.target e (f k)
  refine ae_inconsistent μ F hm ?_
  intro ε _ he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sequence_vanishes hmd hq hp hb hN he) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hs] with k hk
  exact (chance_le _ _ _ _ _).trans
    (le_iSup_of_le (P k) (le_iSup_of_le hk (le_iSup_of_le (rows k) le_rfl)))

/-- One prior for all subcritical sample counts. The same property covers an
unknown strength and a single fixed known strength. -/
def Necessary (known : Bool) (v : ℝ) (μ : Measure Θ) (θ : Θ → Law) : Prop :=
  (∀ x, Admissible known v (θ x)) ∧
  (∀ x i, 0 < (θ x).q i ∧ (θ x).q i < 2) ∧
  ∀ m : ℕ, m < 2 * dimension known → ∀ b : ℝ, 1 ≤ b →
    ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
    (∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
      Tendsto (fun k => uniformBest μ θ m b (N k) (ε k)) atTop (𝓝 0)) ∧
    (∀ P : ℕ → ℕ, (∀ᶠ k in atTop, Probe.Side (N k) (P k) b) →
      ∀ rows : ∀ k, Rows (N k), ∀ f : ∀ k, Estimator (View Unit m (N k) (P k)),
        ∀ᵐ x ∂μ, ¬∀ e : ℝ, 0 < e → Tendsto
          (fun k => chance (fun y => groupView (rows k) (θ y) m (P k))
            (matrixTarget θ) e (f k) x) atTop (𝓝 1))

theorem necessary [IsProbabilityMeasure μ] {known : Bool} {v : ℝ}
    (ha : ∀ x, Admissible known v (θ x))
    (hi : ∀ x i, 0 < (θ x).q i ∧ (θ x).q i < 2)
    (hq : Measurable fun x => (θ x).q) (hp : MatrixPrior μ θ (dimension known) V) :
    Necessary known v μ θ := by
  refine ⟨ha, hi, ?_⟩
  intro m hmd b hb N hN
  exact ⟨fun _ he => sequence_vanishes hmd hq hp hb hN he,
    fun _ hs rows f => ae_failure hmd hq hp hb hN hs rows f⟩

theorem necessity_known : Necessary true arcStrength arcPrior arc :=
  necessary (fun t _ => arc_known t) arc_interior arc_measurable prior_known

theorem necessity_unknown (v : ℝ) : Necessary false v rectanglePrior rectangle :=
  necessary (fun _ h => by contradiction) rectangle_interior rectangle_measurable prior_unknown

theorem failure_of_necessary [IsProbabilityMeasure μ] {known : Bool} {v : ℝ}
    (h : Necessary known v μ θ) (hmd : m < 2 * dimension known) (hb : 1 ≤ b)
    {N P : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ k in atTop, Probe.Side (N k) (P k) b) (rows : ∀ k, Rows (N k))
    (f : ∀ k, Estimator (View Unit m (N k) (P k))) :
    ∃ a : Law, Admissible known v a ∧ (∀ i, 0 < a.q i ∧ a.q i < 2) ∧
      ∃ e : ℝ, 0 < e ∧ ¬ Tendsto (fun k =>
        chance (fun y => groupView (rows k) y m (P k)) Law.target e (f k) a)
          atTop (𝓝 1) := by
  obtain ⟨x, hx⟩ := ((h.2.2 m hmd b hb N hN).2 P hs rows f).exists
  push Not at hx
  exact ⟨θ x, h.1 x, h.2.1 x, hx⟩

/-- For fewer than two matrices at known strength or four at unknown strength,
every estimator fails at some fixed interior law and fixed positive tolerance.
The counterexample in the known case is at the stated common strength. -/
theorem proposition6_lower {known : Bool} (hmd : m < 2 * dimension known) (hb : 1 ≤ b)
    {N P : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ k in atTop, Probe.Side (N k) (P k) b) (rows : ∀ k, Rows (N k))
    (f : ∀ k, Estimator (View Unit m (N k) (P k))) :
    ∃ a : Law, Admissible known arcStrength a ∧ (∀ i, 0 < a.q i ∧ a.q i < 2) ∧
      ∃ e : ℝ, 0 < e ∧ ¬ Tendsto (fun k =>
        chance (fun y => groupView (rows k) y m (P k)) Law.target e (f k) a)
          atTop (𝓝 1) := by
  cases known
  · exact failure_of_necessary (necessity_unknown _) hmd hb hN hs rows f
  · exact failure_of_necessary necessity_known hmd hb hN hs rows f

end GraphClustering.MatrixGeo
end
