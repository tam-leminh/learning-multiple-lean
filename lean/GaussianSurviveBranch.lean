module

public import GaussianSurviveEnvelope
public import Lemma16Second
public import SearchLimitBrownian

/-! Each independent branch starts at time zero. Keeping that initial
constraint gives a bound valid for negative thresholds, which can then be
integrated against any Gaussian starting value. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GaussianSurvive


open Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical ProbabilityTheory

variable {v : ℕ → ℝ≥0} {n : ℕ} {c C : ℝ}

abbrev Sample := ℝ≥0 → ℝ

def sample (v : ℕ → ℝ≥0) (n : ℕ) (ω : Sample) (i : Fin (n+1)) := ω (v i)

def sampleCov (v : ℕ → ℝ≥0) (n : ℕ) (i j : Fin (n+1)) := (min (v i) (v j) : ℝ≥0).val

theorem sample_law (v : ℕ → ℝ≥0) (n : ℕ) :
    Centered SearchLimit.law (sample v n) (sampleCov v n) := by
  have h := SearchLimit.pre_brownian
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (v i), ?_,
    fun i => h.integral_eval (v i), fun i j => h.covariance_eval (v i) (v j)⟩
  let S := univ.image (fun i : Fin (n+1) => v i)
  let p (i : Fin (n+1)) : ↥S := ⟨v i,mem_image_of_mem _ (mem_univ i)⟩
  let L : (↥S → ℝ) →L[ℝ] (Fin (n+1) → ℝ) := .pi fun i => ContinuousLinearMap.proj (p i)
  exact (h.isGaussianProcess.hasGaussianLaw S).map L

theorem sample_bound (c C : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {v : ℕ → ℝ≥0}, 0 < n → BrownianBelow.Grid v n c C →
      Envelope SearchLimit.law (sample v n) (2*K/√(n:ℝ)) (1/2) := by
  obtain ⟨K,hK,h⟩ := lemma16_second.{0} 0 c C le_rfl hc
  refine ⟨K,hK,?_⟩
  intro n v hn hv y
  rcases le_or_gt 0 y with hy | hy
  · have ht := h SearchLimit.pre_brownian v n y hv.zero hn hy hv.gap
    have hs : {ω | ∀ i, sample v n ω i ≤ y} ⊆
        {ω : Sample | ∀ i ∈ Icc 1 n, ω (v i) ≤ y + 0 * (i:ℝ)^(1/4:ℝ)} := by
      intro ω hω i hi
      rw [zero_mul,add_zero]
      exact hω ⟨i,Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩
    refine (measureReal_mono hs).trans (ht.trans ?_)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hl : 1+y ≤ 2 * exp (1/2*y) := by linarith only [add_one_le_exp (1/2*y)]
    linarith only [mul_le_mul_of_nonneg_left hl hK.le]
  · have hz : SearchLimit.law.real {ω | ∀ i, sample v n ω i ≤ y} = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
      apply measure_mono_null _ (ae_iff.mp SearchLimit.pre_brownian.eval_zero_ae_eq_zero)
      intro ω hω hzero
      have ht : ω (v 0) ≤ y := hω 0
      rw [hv.zero,hzero] at ht
      exact hy.not_ge ht
    rw [hz]
    positivity

end GraphClustering.GaussianSurvive
end
