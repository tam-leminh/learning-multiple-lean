module

public import BrownianBelowHalf

/-! Lean Lemma 16(ii) of Appendix K, uniformly over deterministic time grids. We
use only the finite-dimensional Brownian laws, so sample continuity is optional. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering


open Real MeasureTheory ProbabilityTheory BrownianBelow
open scoped NNReal

universe u

/-- The probability of no strict crossing through index `l` is bounded by a
constant depending only on `A` and the lower and upper grid spacings. -/
theorem lemma16_second (A c C : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      {W : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal W P →
      ∀ (v : ℕ → ℝ≥0) (l : ℕ) (b : ℝ), v 0 = 0 → 0 < l → 0 ≤ b →
        (∀ i < l, c ≤ (v (i+1):ℝ) - v i ∧ (v (i+1):ℝ) - v i ≤ C) →
        P.real {ω | ∀ i ∈ Icc 1 l, W (v i) ω ≤ b + A * (i:ℝ)^(1/4:ℝ)} ≤
          K * (1+b) / √(l:ℝ) := by
  obtain ⟨K,hK,hrec⟩ := recursion (by positivity : 0 ≤ A+1) (sixth_nonneg C) (width_pos hc)
  refine ⟨K,hK,?_⟩
  intro Ω m P W h v l b h0 hl hb hgap
  have hv : Grid v l c C := ⟨hc,h0,hgap⟩
  have ht := hrec b l (Q W v P b A) (D W v P b A) hb (Q_nonneg _ _ _ _ _)
    (Q_zero h v b A).le (D_zero h v b A).le
    (fun _ hi => hv.D_step h hb hA hi) (fun _ hn hn' => hv.Q_half h b A hn hn')
  change P.real (below W v b A l) ≤ _
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one))
    measureReal_nonneg).trans ht

end GraphClustering
end
