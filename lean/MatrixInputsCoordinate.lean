module

public import MatrixInputsEvent
public import ReplicateScores
public import CycleDiagUniform

/-! Diagonal weights for the observed three-group matrices and their actual cycle coordinates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Three GraphClustering.Replicate GraphClustering.Probe GraphClustering.Angular
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.MatrixInputs

variable {m n p : ℕ} {b : ℝ} {r : Rows n} {θ ϕ ψ : Law}
variable {x : Latent n p} {c : ℕ → ℝ}

def weight (r : Rows n) (ϕ : Law) := entries (H r ϕ)

theorem weight_diagonal (r : Rows n) (ϕ : Law) :
    weight r ϕ = Matrix.diagonal (fun i => ϕ.f (r.loc i)) := by
  have h : operator (Matrix.diagonal (fun i => ϕ.f (r.loc i))) = H r ϕ := by
    ext z i
    change (operator (Matrix.diagonal (fun i => ϕ.f (r.loc i))) z).ofLp i = _
    rw [operator_apply, Matrix.mulVec_diagonal]
    rfl
  rw [weight, ← h, entries_operator]

theorem weight_symm (r : Rows n) (ϕ : Law) : (weight r ϕ).IsSymm :=
  symm_entries (diag_sym _)

theorem weight_two (r : Rows n) (ϕ : Law) : Matrix.trace (weight r ϕ ^ 2) = (n:ℝ) := by
  rw [weight, trace_entries_pow, trace_normal]

theorem weight_four (r : Rows n) (ϕ : Law) : Matrix.trace (weight r ϕ ^ 4) ≤ 16 * (n:ℝ) := by
  rw [weight, trace_entries_pow]
  exact fourth_bound _ _

theorem weight_mixed (r : Rows n) (ϕ ψ : Law) :
    Matrix.trace (weight r ϕ * weight r ψ) = n * dot ϕ.f ψ.f := by
  have h : weight r ϕ * weight r ψ = entries (H r ϕ * H r ψ) := by
    rw [weight, weight, entries, entries, entries, map_mul]
  rw [h, trace_entries, trace_pair]

theorem normalized_mixed (r : Rows n) (hn : 0 < n) (ϕ ψ : Law) :
    Path.innerTrace (weight r ϕ) (weight r ψ) = dot ϕ.f ψ.f := by
  rw [Path.innerTrace, weight_mixed, mul_div_cancel_left₀ _ (by positivity)]

theorem normalized_self (r : Rows n) (hn : 0 < n) (ϕ : Law) :
    Path.innerTrace (weight r ϕ) (weight r ϕ) = 1 := by
  rw [normalized_mixed r hn, ϕ.normed]

def coordinate (r : Rows n) (θ ϕ : Law) (x : Latent n p) (c : ℕ → ℝ) :
    Cycle.Coordinate (Fin n) (Fin p) where
  H := weight r ϕ
  symm := weight_symm r ϕ
  ν := θ.ν
  strength := θ.positive.le
  X := (X r θ x.2.2).ofLp
  U := (U x.2.1).ofLp
  c := c

def level (r : Rows n) (θ ϕ : Law) (x : Latent n p) : ℝ :=
  θ.ν * ⟪X r θ x.2.2, H r ϕ (X r θ x.2.2)⟫ * ‖U x.2.1‖^2

theorem coordinate_level (r : Rows n) (θ ϕ : Law) (x : Latent n p) (c : ℕ → ℝ) :
    (coordinate r θ ϕ x c).level = level r θ ϕ x := by
  change Cycle.signal (entries (H r ϕ)) θ.ν (X r θ x.2.2).ofLp (U x.2.1).ofLp = _
  rw [Cycle.signal, entries_apply, inner_dot, inner_dot, real_inner_self_eq_norm_sq]
  rfl

theorem coordinate_offset (r : Rows n) (θ ϕ : Law) (x : Latent n p) (c : ℕ → ℝ) :
    (coordinate r θ ϕ x c).offset = Cycle.noiseMatrix (M r θ x.2.1 x.2.2).ofLp := by
  simp only [Cycle.Coordinate.offset, coordinate, Cycle.shift, Cycle.cycleScale, Fintype.card_fin]
  ext i j
  rfl

theorem level_nonneg (r : Rows n) (θ ϕ : Law) (x : Latent n p) :
    0 ≤ level r θ ϕ x := by
  apply mul_nonneg _ (sq_nonneg _)
  apply mul_nonneg θ.positive.le
  simp only [PiLp.inner_apply, Real.inner_apply, H, diag_apply]
  exact sum_nonneg fun i _ => by
    rw [mul_left_comm]
    exact mul_nonneg (ϕ.range _).1 (mul_self_nonneg _)

theorem level_measurable (r : Rows n) (θ ϕ : Law) :
    Measurable (level (p := p) r θ ϕ) := by
  apply Continuous.measurable
  unfold level X U
  fun_prop

theorem direction_sq (hb : 1 ≤ b) (hs : Side n p b) (hx : x ∈ single r p b) :
    ‖U x.2.1‖^2 ≤ 2 := by
  linarith [(abs_le.mp (single_radial hb hs hx)).2, scale_small hs.hn]

theorem form_profile (θ ϕ : Law) (hb : 1 ≤ b) (hn : 0 < n) (hx : x ∈ single r p b) :
    |θ.ν * ⟪X r θ x.2.2, H r ϕ (X r θ x.2.2)⟫ - dot θ.f ϕ.f| ≤
      2 * Path.scale n := by
  refine (dot_signal r θ ϕ hn (single_keep θ hb hn hx).2).trans ?_
  have ht := threshold_pos hb hn
  have hh : 2 * threshold b n / √n ≤ b * (2 * threshold b n) / √n :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hb) (by positivity)
  rw [threshold_ratio hb hn] at hh
  rw [mul_div_assoc]
  linarith

theorem level_profile (θ ϕ : Law) (hb : 1 ≤ b) (hs : Side n p b) (hx : x ∈ single r p b) :
    |level r θ ϕ x - dot θ.f ϕ.f| ≤ 5 * Path.scale n := by
  let v := θ.ν * ⟪X r θ x.2.2, H r ϕ (X r θ x.2.2)⟫
  have h : level r θ ϕ x - dot θ.f ϕ.f =
      (v - dot θ.f ϕ.f) * ‖U x.2.1‖^2 + dot θ.f ϕ.f * (‖U x.2.1‖^2 - 1) := by
    unfold level v
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖U x.2.1‖), abs_mul,
    abs_of_nonneg (gap_bound θ ϕ).1]
  have h1 := mul_le_mul (form_profile θ ϕ hb hs.hn hx) (direction_sq hb hs hx)
    (sq_nonneg _) (by have := scale_pos hs.hn; positivity)
  have h2 := mul_le_mul (gap_bound θ ϕ).2 (single_radial hb hs hx)
    (abs_nonneg _) zero_le_one
  unfold v
  linarith [scale_pos hs.hn]

theorem level_upper (θ ϕ : Law) (hb : 1 ≤ b) (hs : Side n p b) (hx : x ∈ single r p b) :
    |level r θ ϕ x| ≤ 1 + 5 * Path.scale n := by
  rw [abs_of_nonneg (level_nonneg _ _ _ _)]
  linarith [(abs_le.mp (level_profile θ ϕ hb hs hx)).2, (gap_bound θ ϕ).2]

theorem coordinate_hyp (θ ϕ : Law) (hb : 1 ≤ b) (hs : Side n p b)
    (hx : x ∈ single r p b) {D : ℕ} {C L : ℝ} (hC : 16 ≤ C) (hL : 1 ≤ L)
    (hc : ∀ k ∈ Icc 3 D, |c k| ≤ C) :
    Cycle.Diag.Hyp D C L (coordinate r θ ϕ x c) := by
  have hk := (single_keep θ hb hs.hn hx).2
  have hX := x_size r θ hs.hn (threshold_size hb hs).1 hk
  have hHL : C ≤ C * L := le_mul_of_one_le_right (by linarith) hL
  constructor
  · rw [Fintype.card_fin]
    exact weight_two _ _
  · rw [Fintype.card_fin]
    exact (weight_four _ _).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · exact θ.strength.trans (by linarith)
  · change √((X r θ x.2.2).ofLp ⬝ᵥ (X r θ x.2.2).ofLp) ≤ C
    rw [norm_dot]
    linarith
  · change √((U x.2.1).ofLp ⬝ᵥ (U x.2.1).ofLp) ≤ C
    rw [norm_dot]
    nlinarith [direction_sq hb hs hx]
  · simp only [coordinate, weight, entries_apply, norm_dot]
    linarith [weight_size r ϕ (X r θ x.2.2)]
  · rw [coordinate_level, Fintype.card_fin]
    refine (level_upper θ ϕ hb hs hx).trans ?_
    rw [neg_div]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (scale_pos hs.hn).le)
  · exact hc

theorem coordinate_comparison (r : Rows n) (hn : 0 < n) (θ ϕ ψ : Law)
    (x : Latent n p) (c d : ℕ → ℝ) (D : ℕ) :
    Cycle.Coordinate.comparison D (coordinate r θ ϕ x c) (coordinate r θ ψ x d) =
      ∑ k ∈ Icc 3 D, c k * d k / (2 * k) * (dot ϕ.f ψ.f)^k := by
  have h := normalized_mixed r hn ϕ ψ
  unfold Path.innerTrace at h
  simp only [Cycle.Coordinate.comparison, Cycle.comparisonCov, coordinate, Fintype.card_fin, h]

end GraphClustering.MatrixInputs
end
