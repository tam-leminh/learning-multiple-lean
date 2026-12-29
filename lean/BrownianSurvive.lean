module

public import BrownianSurviveVariance

/-! Lemma 12(ii), Step 1. On a finite grid the first two stopped gap
moments yield the lower survival estimate for every positive horizon. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering


open Real MeasureTheory ProbabilityTheory BrownianBelow BrownianSurvive
open scoped NNReal

universe u

/-- A sufficiently high initial boundary leaves probability of order at least
`1 / √J` below the falling fourth-root barrier, uniformly in the grid. -/
theorem brownian_survive (a c C : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∃ d : ℝ, 0 < d ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ},
        IsPreBrownianReal W P → ∀ (t : ℕ → ℝ≥0) (J : ℕ), t 0 = 0 → 0 < J →
        (∀ i < J, c ≤ (t (i+1):ℝ) - t i ∧ (t (i+1):ℝ) - t i ≤ C) →
        d / √(J:ℝ) ≤ P.real {ω | ∀ i ∈ Icc 1 J, W (t i) ω ≤ b-1-a*(i:ℝ)^(1/4:ℝ)} := by
  obtain ⟨K,hK,hp⟩ := falling_upper.{u} c C hc
  obtain ⟨B,hB,hd⟩ := moment_lower ha hK C
  refine ⟨B+1,by linarith,?_⟩
  intro b hb
  obtain ⟨d,hd',hbound⟩ := hd (b-1) (by linarith)
  refine ⟨d,hd',?_⟩
  intro Ω m P W h t J h₀ hJ hgap
  let _ := h.isGaussianProcess.isProbabilityMeasure
  have hv : Grid t J c C := ⟨hc,h₀,hgap⟩
  let f := depth W t (b-1) a
  have hz := depth_zero h hv (b-1) a
  have hm : (∫ ω, f 0 ω ∂P) = b-1 := by
    rw [integral_congr_ae hz]
    simp
  have hs : (∫ ω, f 0 ω ^ 2 ∂P) = (b-1)^2 := by
    have he : (fun ω => f 0 ω ^ 2) =ᵐ[P] fun _ => (b-1)^2 := hz.pow_const 2
    rw [integral_congr_ae he]
    simp
  have he := hbound J (fun i => P.real (below W t (b-1) (-a) i))
    (fun i => ∫ ω, f i ω ∂P) (fun i => ∫ ω, f i ω ^ 2 ∂P) hJ hm hs
    (fun i hi => ⟨measureReal_nonneg,measureReal_le_one,hp h hv ha (by linarith) i hi.le⟩)
    (fun _ hi => mean_step h hv (b-1) a hi)
    (fun _ hi => second_step h hv (b-1) ha hi) (depth_cs h t (b-1) a J)
  simpa only [below,boundary,root,neg_mul,sub_eq_add_neg] using he

end GraphClustering
end
