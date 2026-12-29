module

public import MatrixInputsView

/-! Candidate and pure-noise scores in the common noise coordinates of Appendix I. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Three GraphClustering.Replicate GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle GraphClustering.Cycle.Multi
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.MatrixInputs

variable {m n p : ℕ} {b : ℝ} {r : Rows n} {θ ϕ ψ : Law}

variable {C : ℝ} {x : Sources m n p} {D j : ℕ}

def scaleData (r : Rows n) (θ ϕ : Law) (x : Latent n p) : ScaleData n p where
  H := weight r ϕ
  G := weight r θ
  X := (X r θ x.2.2).ofLp
  U := (U x.2.1).ofLp
  ν := θ.ν
  strength := θ.positive.le
  symmH := weight_symm _ _
  symmG := weight_symm _ _
  traceH := weight_two _ _
  traceG := weight_two _ _

theorem scaleData_level (r : Rows n) (θ ϕ : Law) (w : Latent n p) :
    (scaleData r θ ϕ w).level = level r θ ϕ w :=
  coordinate_level r θ ϕ w (fun _ => 1)

theorem scaleData_trace (r : Rows n) (θ ϕ : Law) (w : Latent n p) (hn : 0 < n) :
    Path.innerTrace (scaleData r θ ϕ w).H (scaleData r θ ϕ w).G = dot θ.f ϕ.f := by
  change Path.innerTrace (weight r ϕ) (weight r θ) = _
  rw [Path.innerTrace, Matrix.trace_mul_comm]
  exact normalized_mixed r hn θ ϕ

theorem accurate (θ ϕ : Law) (hb : 1 ≤ b) (hs : Side n p b)
    {w : Latent n p} (hw : w ∈ single r p b) :
    (scaleData r θ ϕ w).Accurate (dot θ.f ϕ.f) 1 (5 * Path.scale n) := by
  constructor
  · rw [scaleData_level, one_mul]
    exact level_profile θ ϕ hb hs hw
  · rw [scaleData_trace _ _ _ _ hs.hn, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (scale_pos hs.hn).le

def inputs (r : Rows n) (θ ϕ : Law) (x : Sources m n p) :=
  fun i => scaleData r θ ϕ (x i)

def candidateScore (r : Rows n) (ϕ : Law) (j : ℕ) (Y : View Unit m n p) :=
  score (fun _ => H r ϕ) j Y.2

theorem measurable_candidateScore (r : Rows n) (ϕ : Law) (j : ℕ) :
    Measurable (candidateScore (m := m) (p := p) r ϕ j) :=
  (mscore _ _).comp measurable_snd

theorem candidateScore_eq (r : Rows n) (θ ϕ : Law) (x : Sources m n p) (j : ℕ)
    (z : Sample m n p) :
    candidateScore r ϕ j (observe r θ x z) = ScaleData.candidate (inputs r θ ϕ x) j z := by
  unfold candidateScore Replicate.score ScaleData.candidate
  refine sum_congr rfl fun i _ => ?_
  rw [observed_matrix r θ ϕ x (fun _ => 1)]
  rfl

theorem through_le (D k : ℕ) : |throughOrder D k| ≤ 1 := by
  unfold throughOrder
  split <;> norm_num

def pure (r : Rows n) (θ : Law) (p : ℕ) (c : ℕ → ℝ) : Coordinate (Fin n) (Fin p) :=
  ⟨weight r θ, weight_symm r θ, 0, le_rfl, 0, 0, c⟩

theorem pure_hyp (r : Rows n) (θ : Law) (p : ℕ) {L : ℝ} (hC : 16 ≤ C) (hL : 1 ≤ L)
    {c : ℕ → ℝ} (hc : ∀ k ∈ Icc 3 D, |c k| ≤ C) :
    Diag.Hyp D C L (pure r θ p c) := by
  have h0 : 0 < C := by linarith
  have h1 : 0 < L := by linarith
  constructor
  · rw [Fintype.card_fin]
    exact weight_two _ _
  · rw [Fintype.card_fin]
    exact (weight_four _ _).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · exact h0.le
  · simp [pure, h0.le]
  · simp [pure, h0.le]
  · simp only [pure, Matrix.mulVec_zero, zero_dotProduct, Real.sqrt_zero]
    positivity
  · simp only [pure, Coordinate.level, signal, zero_mul, abs_zero]
    positivity
  · exact hc

theorem inputs_hyp (θ ϕ : Law) (hb : 1 ≤ b) (hs : Side n p b)
    (hx : x ∈ good r m p b) (hC : 16 ≤ C) (hL : 1 ≤ log n) (k : ℕ) (i : Fin m × Bool) :
    Diag.Hyp D C (log n) (ScaleData.coordinates k (inputs r θ ϕ x) i) := by
  rcases i with ⟨i, _ | _⟩
  · exact pure_hyp r θ p hC hL (c := throughOrder k) fun t _ =>
      (through_le _ _).trans (by linarith)
  · exact coordinate_hyp θ ϕ hb hs (hx i) hC hL (c := fun _ => 1) fun _ _ => by
      rw [abs_one]
      linarith

theorem value_sum (r : Rows n) (θ ϕ : Law) (x : Sources m n p) (j : ℕ)
    (z : Sample m n p) :
    candidateScore r ϕ j (observe r θ x z) =
      ∑ i, (coordinate r θ ϕ (x i) (fun _ => 1)).value (4^j) (z i) :=
  by
    unfold candidateScore Replicate.score
    exact sum_congr rfl fun i _ => observed_value r θ ϕ x (fun _ => 1) (4^j) z i

theorem value_integrable (A : Coordinate (Fin n) (Fin p)) (D : ℕ) :
    Integrable (A.value D) (Cycle.noise (Fin n × Fin p)) := by
  let _ : IsProbabilityMeasure (Cycle.noise (Fin n × Fin p)) := by
    unfold Cycle.noise
    infer_instance
  exact (memLp_weightedScore D A.c A.H A.offset).integrable (by norm_num)

theorem raw_eval (i : Fin m) :
    MeasurePreserving (fun z : Sample m n p => z i)
      (raw m n p) (Cycle.noise (Fin n × Fin p)) := by
  let _ : IsProbabilityMeasure (Cycle.noise (Fin n × Fin p)) := by
    unfold Cycle.noise
    infer_instance
  exact measurePreserving_eval (fun _ => Cycle.noise (Fin n × Fin p)) i

theorem value_integral (A : Coordinate (Fin n) (Fin p)) (D : ℕ) (i : Fin m) :
    (∫ z, A.value D (z i) ∂raw m n p) =
      ∫ z, A.value D z ∂Cycle.noise (Fin n × Fin p) := by
  have he := raw_eval (n := n) (p := p) i
  rw [← he.map_eq]
  exact (integral_map he.measurable.aemeasurable
    (by rw [he.map_eq]; exact (value_integrable A D).aestronglyMeasurable)).symm

theorem candidate_mean [NeZero n] [NeZero p] (r : Rows n) (θ ϕ : Law)
    (x : Sources m n p) (j : ℕ) :
    (∫ z, candidateScore r ϕ j (observe r θ x z) ∂raw m n p) =
      ScaleData.center (inputs r θ ϕ x) j := by
  simp_rw [value_sum]
  have hint (i : Fin m) : Integrable
      (fun z : Sample m n p => (coordinate r θ ϕ (x i) (fun _ => 1)).value (4^j) (z i))
      (raw m n p) := by
    have hv := (raw_eval (n := n) (p := p) i).integrable_comp_of_integrable
      (value_integrable (coordinate r θ ϕ (x i) (fun _ => 1)) (4^j))
    simpa only [Function.comp_def] using hv
  rw [integral_finsetSum univ (fun i _ => hint i)]
  unfold ScaleData.center
  refine sum_congr rfl fun i _ => ?_
  rw [value_integral, conditional_mean, inputs, scaleData_level]
  unfold weightedMean prefixMean
  exact sum_congr rfl fun k _ => by ring

def residualScore (r : Rows n) (θ : Law) (x : Sources m n p) (h : ℕ)
    (Y : View Unit m n p) :=
  Replicate.score (fun _ => H r θ) h (Y.2 - population r θ x)

theorem residual_zero (r : Rows n) (θ : Law) (x : Sources m n p) (Y : View Unit m n p) :
    residualScore r θ x 0 Y = 0 := score_zero _ _

theorem residual_eq (r : Rows n) (θ ϕ : Law) (x : Sources m n p)
    (h : ℕ) (z : Sample m n p) :
    residualScore r θ x h (observe r θ x z) = ScaleData.purePrefix (inputs r θ ϕ x) h z := by
  simp only [residualScore, observe, add_sub_cancel_right]
  rfl

theorem candidate_residual (r : Rows n) (θ ϕ : Law) (x : Sources m n p)
    {h j : ℕ} (hle : h ≤ j) (z : Sample m n p) :
    signedSum (4^j) (ScaleData.coordinates (4^h) (inputs r θ ϕ x))
        Prod.fst ScaleData.signs z =
      candidateScore r ϕ j (observe r θ x z) - ScaleData.center (inputs r θ ϕ x) j -
        residualScore r θ x h (observe r θ x z) := by
  rw [candidateScore_eq, residual_eq r θ ϕ]
  exact ScaleData.centered_eq _ hle z

def prefixCoords (r : Rows n) (θ ϕ : Law) (x : Sources m n p) (j : ℕ) :=
  fun i => coordinate r θ ϕ (x i) (throughOrder (4^j))

theorem prefix_hyp (θ ϕ : Law) (hb : 1 ≤ b) (hs : Side n p b)
    (hx : x ∈ good r m p b) (hC : 16 ≤ C) (hL : 1 ≤ log n) (j : ℕ) (i : Fin m) :
    Diag.Hyp D C (log n) (prefixCoords r θ ϕ x j i) :=
  coordinate_hyp θ ϕ hb hs (hx i) hC hL
    fun k _ => (through_le _ _).trans (by linarith)

theorem candidate_centered (r : Rows n) (θ ϕ : Law) (x : Sources m n p)
    (hle : 4^j ≤ D) (z : Sample m n p) :
    signedSum D (prefixCoords r θ ϕ x j) id (fun _ => 1) z =
      candidateScore r ϕ j (observe r θ x z) - ScaleData.center (inputs r θ ϕ x) j := by
  rw [value_sum]
  simp only [signedSum, one_mul, id_eq, ScaleData.center, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [prefixCoords, Coordinate.centered, coordinate_level, inputs, scaleData_level,
    Coordinate.value, coordinate_offset, Coordinate.value, coordinate_offset]
  exact congrArg₂ (· - ·) (short_score hle _ _) (short_mean hle _)

theorem candidate_comparison [NeZero n] (r : Rows n) (θ ϕ : Law)
    (x : Sources m n p) (hle : 4^j ≤ D) :
    comparisonVar D (prefixCoords r θ ϕ x j) id (fun _ => 1) = cycleTime m j := by
  simp only [comparisonVar, replicateForm, id_eq, one_mul, sum_ite_eq, mem_univ, ite_true]
  refine Eq.trans (b := ∑ _i : Fin m, prefixMean (4^j) 1)
    (sum_congr rfl fun _ _ => comparison_short (weight_two r ϕ) hle) ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, time_eq]

theorem mixed_prefix (r : Rows n) (hn : 0 < n) (ϕ ψ : Law) {k : ℕ} (hle : k ≤ D) :
    comparisonCov D (fun _ => 1) (throughOrder k) (weight r ϕ) (weight r ψ) =
      prefixMean k (dot ϕ.f ψ.f) := by
  rw [comparison_prefix _ _ hle, normalized_mixed r hn]

theorem residual_comparison [NeZero n] (r : Rows n) (θ ϕ : Law) (x : Sources m n p)
    {h j : ℕ} (hle : h ≤ j) :
    ScaleData.compVar (inputs r θ ϕ x) j h =
      cycleTime m j + cycleTime m h - 2 * m * prefixMean (4^h) (dot θ.f ϕ.f) := by
  have he : dot ϕ.f θ.f = dot θ.f ϕ.f := by
    rw [dot_gap, dot_gap, MatrixGeo.gap_symm]
  have hh : (4:ℕ)^h ≤ 4^j := Nat.pow_le_pow_right (by decide) hle
  rw [ScaleData.compVar_eq]
  simp only [inputs, scaleData, differenceVariance, comparison_self (weight_two r ϕ),
    comparison_short (weight_two r θ) hh, mixed_prefix r (NeZero.pos n) ϕ θ hh,
    he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← time_eq, ← time_eq]
  ring

end GraphClustering.MatrixInputs
end
