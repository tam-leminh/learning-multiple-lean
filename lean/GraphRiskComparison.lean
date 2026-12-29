module

public import GraphRisk

/-! A fixed-tolerance tail lower bound for minimax squared error. The comparison also yields every fixed-tolerance upper rate. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.GraphSample

open Inference LocalLaw

variable {ℓ m n p : ℕ} {F : Classes ℓ} {g : Cube.Given}
variable {b l t c C : ℝ}

theorem failure_le_loss {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (e : Estimator Ω)
    (c : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (t ^ 2) * failure μ e c t ≤ squaredLoss μ e c := by
  let s := {w | t < |e.output w - c|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (e.measurable.sub measurable_const))
  change ENNReal.ofReal (t ^ 2) * (μ ⊗ₘ e.random) s ≤ _
  rw [← setLIntegral_const, ← lintegral_indicator hs]
  refine lintegral_mono fun w => ?_
  rw [Set.indicator_apply]
  split
  next hw =>
    refine ENNReal.ofReal_le_ofReal ?_
    have h : t ≤ |e.output w - c| := le_of_lt hw
    exact (pow_le_pow_left₀ ht h 2).trans_eq (sq_abs _)
  exact bot_le

theorem tail_le_mse (F : Classes ℓ) (g : Cube.Given) (m n p : ℕ) (l : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (t ^ 2) * tail F g m n p l t ≤ mse F g m n p l := by
  unfold mse tail
  refine le_iInf fun f => le_trans (mul_le_mul_of_nonneg_left (iInf_le _ f) bot_le) ?_
  simp_rw [ENNReal.mul_iSup]
  exact iSup_mono fun P => iSup_mono fun _ => failure_le_loss _ _ _ ht

theorem tail_le_of_mse_le {q : ℝ} (ht : 0 < t)
    (h : mse F g m n p l ≤ ENNReal.ofReal (C / q)) :
    tail F g m n p l t ≤ ENNReal.ofReal ((C / t ^ 2) / q) := by
  rw [div_right_comm, ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]
  apply (ENNReal.le_div_iff_mul_le
    (.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht)).ne') (.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact (tail_le_mse F g m n p l ht.le).trans h

theorem mse_ge_of_tail_ge {q : ℝ} (ht : 0 ≤ t)
    (h : ENNReal.ofReal (c / q) ≤ tail F g m n p l t) :
    ENNReal.ofReal (t ^ 2 * c / q) ≤ mse F g m n p l := by
  rw [mul_div_assoc, ENNReal.ofReal_mul (sq_nonneg t)]
  exact (mul_le_mul_of_nonneg_left h bot_le).trans (tail_le_mse F g m n p l ht)

end GraphClustering.GraphSample
end
