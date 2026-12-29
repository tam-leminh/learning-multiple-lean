module

public import PairedSurvivalKernel
public import ReplicateHorizon

/-! Uniform control of the time cutoff times a scale error and the
conversion from a squared profile gap to a separated trace. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.Replicate.Paired

open Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
  GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical ProbabilityTheory

variable {m n p J j M : ℕ} {A : Bool → Fin m → Op n} {x : Bool → Fin m → Spike n p}
  {B C d a b L K T : ℝ}


variable {E Δ e : ℝ}

theorem drift_event {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    (ht' : ∀ᶠ n in atTop, T n ≤ log n/6) (hE : 0 ≤ E) (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ j : ℕ, (j:ℝ) ≤ T n^(1/8:ℝ) → ∀ e ≤ E*Path.scale n,
      (4:ℝ)^j * e ≤ d := by
  have hr := (ScaleData.deficit_decay ht).const_mul E
  rw [mul_zero] at hr
  filter_upwards [horizon_event ht, ht',hr.eventually_le_const hd,eventually_gt_atTop 0]
    with n hn hu hv hp
  intro j hj e he
  have hh : j ≤ boundaryHorizon (T n) := (hn.2.2 j hj).trans (Nat.div_le_self _ _)
  have hs : Path.scale n ≤ exp (-2*T n) := by
    rw [Path.scale,rpow_def_of_pos (by positivity),exp_le_exp]
    linarith only [hu]
  refine le_trans ?_ hv
  rw [mul_left_comm E]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (4:ℝ)^j)).trans
    (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hh)
      (mul_le_mul_of_nonneg_left hs hE) (mul_nonneg hE (scale_pos hp).le) (by positivity))

theorem trace_gap {G X : Type} [MeasurableSpace X] {P Q : Model G X n p}
    {U V : G → Op n} (hd : 0 < d) (hΔ : spacing (j+1) ≤ Δ)
    (he : (4:ℝ)^j * e ≤ d/8)
    (hmix : ∀ o v w, P.a o v ≠ 0 → Q.a o w ≠ 0 →
      0 ≤ Path.innerTrace (entries (U o)) (entries (V o)) ∧
      Path.innerTrace (entries (U o)) (entries (V o)) ≤ 1 - d*Δ^2 + e) :
    TraceGap P Q U V j (d/8) := by
  intro o v w hv hw
  obtain ⟨hl,hu⟩ := hmix o v w hv hw
  refine ⟨hl,?_⟩
  have hs := spacing_sq (j+1)
  rw [pow_succ] at hs
  have hp : (4:ℝ)^j * Δ^2 ≥ 1/4 := by
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spacing_pos _).le hΔ 2)
      (by positivity : 0 ≤ (4:ℝ)^j)
    linarith only [ha,hs]
  linarith only [he,mul_le_mul_of_nonneg_left hp hd.le,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (4:ℝ)^j)]

end GraphClustering.Replicate.Paired
end
