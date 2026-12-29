module

public import UniformTotal

/-! Success probabilities at all positive sizes. Enlarge the statistical
constant by the square of the fixed cutoff. The success bound on the
initial segment then follows from nonnegativity alone. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace GraphClustering.UniformTotal

open Inference LocalLaw GraphSample

variable {Ω : Type} [MeasurableSpace Ω] {n N p ℓ m : ℕ} {C t c r : ℝ}

def success (μ : Measure Ω) (e : Estimator Ω) (c t : ℝ) :=
  (μ ⊗ₘ e.random).real {w | |e.output w - c| ≤ t}

theorem success_of_failure (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Estimator Ω)
    (hr : 0 ≤ r) (h : failure μ e c t ≤ ENNReal.ofReal r) :
    1-r ≤ success μ e c t := by
  have hS : MeasurableSet {w | t < |e.output w - c|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (e.measurable.sub measurable_const))
  have hu : (μ ⊗ₘ e.random).real {w | t < |e.output w - c|} ≤ r :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hr)
  unfold success
  rw [show {w | |e.output w - c| ≤ t} = {w | t < |e.output w - c|}ᶜ from
    Set.ext fun w => (show |e.output w - c| ≤ t ↔ ¬t < |e.output w - c| from not_lt.symm),measureReal_compl hS,probReal_univ]
  exact sub_le_sub_left hu _

def enlarge (C : ℝ) (N : ℕ) := C + (N:ℝ)^2

theorem enlarge_pos (hC : 0 < C) (N : ℕ) : 0 < enlarge C N :=
  add_pos_of_pos_of_nonneg hC (sq_nonneg _)

theorem extend_accuracy (μ : Measure Ω) (e : Estimator Ω) (z : e.seed)
    (hn : 0 < n) (hC : 0 < C) (ht : 0 ≤ t)
    (h : N ≤ n → IsProbabilityMeasure μ ∧
      failure μ e c (C*t) ≤ ENNReal.ofReal (C/(n:ℝ)^2)) :
    1-enlarge C N/(n:ℝ)^2 ≤ success μ (extend N n e z) c (enlarge C N*t) ∧
    (IsProbabilityMeasure μ → failure μ (extend N n e z) c (enlarge C N*t) ≤
      ENNReal.ofReal (enlarge C N/(n:ℝ)^2)) := by
  by_cases he : N ≤ n
  · rw [extend_eq _ _ he]
    obtain ⟨hμ,hu⟩ := h he
    have hc : C ≤ enlarge C N := le_add_of_nonneg_right (sq_nonneg _)
    have hf : failure μ e c (enlarge C N*t) ≤ ENNReal.ofReal (enlarge C N/(n:ℝ)^2) :=
      le_trans (measure_mono (fun _ hw => lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right hc ht) hw))
        (hu.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hc (sq_nonneg _))))
    exact ⟨success_of_failure μ e (div_nonneg (enlarge_pos hC N).le (sq_nonneg _)) hf,
      fun _ => hf⟩
  have hle : (n:ℝ) ≤ N := by exact_mod_cast (lt_of_not_ge he).le
  have hr : 1 ≤ enlarge C N/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact le_trans (pow_le_pow_left₀ (by positivity) hle 2)
      (le_add_of_nonneg_left hC.le)
  refine ⟨(sub_nonpos.mpr hr).trans measureReal_nonneg,?_⟩
  intro hμ
  exact le_trans prob_le_one (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr)

theorem failure_of_risk (F : Classes ℓ) (g : Cube.Given) (f : GraphSample.Rule m)
    {b l : ℝ} (hp : Probe.Side n p b) (P : Population ℓ) (hP : P ∈ F.atLevel l) :
    failure (law P m n p) (f (CandidateNet.supplied g P) n p) P.covariance t ≤
      risk F g f b n l t :=
  le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le P (le_iSup_of_le hP le_rfl)))

end GraphClustering.UniformTotal
end
