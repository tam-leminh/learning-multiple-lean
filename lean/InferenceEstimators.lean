module

public import FewCompare

/-! Every measurable estimator with a common conditional distribution of its seed. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Inference

variable {Θ Ω : Type} [MeasurableSpace Θ] [MeasurableSpace Ω] {μ : Measure Θ}
variable {c : Θ → ℝ} {ν : Θ → Measure Ω} {e a u : ℝ}


structure Estimator (Ω : Type) [MeasurableSpace Ω] where
  seed : Type
  [space : MeasurableSpace seed]
  random : Kernel Ω seed
  [markov : IsMarkovKernel random]
  output : Ω × seed → ℝ
  measurable : Measurable output

attribute [instance] Estimator.space Estimator.markov

def deterministic (f : Ω → ℝ) (hf : Measurable f) : Estimator Ω where
  seed := Unit
  random := Kernel.const Ω (Measure.dirac ())
  output := f ∘ Prod.fst
  measurable := hf.comp measurable_fst

def chance (ν : Θ → Measure Ω) (c : Θ → ℝ) (e : ℝ) (f : Estimator Ω) (x : Θ) :=
  (ν x ⊗ₘ f.random) {w | |f.output w - c x| ≤ e}

def best (μ : Measure Θ) (ν : Θ → Measure Ω) (c : Θ → ℝ) (e : ℝ) :=
  ⨆ f : Estimator Ω, ∫⁻ x, chance ν c e f x ∂μ

theorem chance_le (μ : Measure Θ) (ν : Θ → Measure Ω) (c : Θ → ℝ) (e : ℝ) (f : Estimator Ω) :
    (∫⁻ x, chance ν c e f x ∂μ) ≤ best μ ν c e :=
  le_iSup (fun f : Estimator Ω => ∫⁻ x, chance ν c e f x ∂μ) f

omit [MeasurableSpace Θ] in
theorem chance_one [∀ x, IsProbabilityMeasure (ν x)] (c : Θ → ℝ) (e : ℝ) (f : Estimator Ω)
    (x : Θ) : chance ν c e f x ≤ 1 := prob_le_one

theorem chance_meas [∀ x, IsProbabilityMeasure (ν x)] (hν : Measurable ν)
    (hc : Measurable c) (e : ℝ) (f : Estimator Ω) : Measurable (chance ν c e f) := by
  let K := Kernel.mk ν hν
  let _ : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (ν x))⟩
  let R : Kernel (Θ × Ω) f.seed := f.random.comap (Prod.snd : Θ × Ω → Ω) measurable_snd
  have hT : MeasurableSet {w : Θ × Ω × f.seed | |f.output w.2 - c w.1| ≤ e} :=
    measurableSet_le (continuous_abs.measurable.comp
      ((f.measurable.comp measurable_snd).sub (hc.comp measurable_fst))) measurable_const
  have hm := Kernel.measurable_kernel_prodMk_left (κ := K ⊗ₖ R) hT
  convert hm using 1
  funext x
  have hx := hT.preimage (measurable_prodMk_left (x := x))
  have he : MeasurableSet {w | |f.output w - c x| ≤ e} := hx
  rw [chance,Measure.compProd_apply he,Kernel.compProd_apply hx]
  rfl

theorem small_tolerance {v : ℝ≥0∞} (hv : 0 < v) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ENNReal.ofReal (2*ξ) < v := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := ENNReal.tendsto_ofReal (hi.const_mul 2)
  rw [mul_zero,ENNReal.ofReal_zero] at he
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and ((hi.eventually (gt_mem_nhds zero_lt_one)).and
    (he.eventually (gt_mem_nhds hv)))).exists

theorem best_vanish {v : ℕ → ℝ≥0∞}
    (h : ∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∃ a u : ℕ → ℝ,
      Tendsto a atTop (𝓝 (2*ξ)) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, v n ≤ penalty (a n) (u n)) :
    Tendsto v atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun b hb => ?_
  obtain ⟨ξ,hξ,hξ',hsmall⟩ := small_tolerance hb
  obtain ⟨a,u,ha,hu,hb'⟩ := h ξ hξ hξ'
  filter_upwards [hb',(penalty_limit ha hu).eventually_le_const hsmall] with n hn hn'
  exact hn.trans hn'

end GraphClustering.Inference
end
