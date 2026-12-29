module

public import InferenceEstimators

/-! Pass from failure at shrinking tolerances to inconsistency for almost every parameter. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Inference

variable {Θ Ω : Type} [MeasurableSpace Θ] [MeasurableSpace Ω] {μ : Measure Θ}
variable {c : Θ → ℝ} {ν : Θ → Measure Ω} {e a u : ℝ}


theorem diagonal_zero (f : ℕ → ℕ → ℝ≥0∞) (hf : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    Tendsto (fun n => f (k n) n) atTop (𝓝 0)) :
    (⨅ k, liminf (f k) atTop) = 0 := by
  by_contra he
  obtain ⟨b,hb,hb'⟩ := exists_between (pos_of_ne_zero he)
  let P := fun n k => b < f k n
  have hp (k : ℕ) : ∀ᶠ n in atTop, P n k :=
    eventually_lt_of_lt_liminf (hb'.trans_le (iInf_le _ k))
  let g := fun n => Nat.findGreatest (P n) n
  have hg : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k,hp k] with n hn hn'
    exact Nat.le_findGreatest hn hn'
  obtain ⟨n,h0,hn⟩ := ((hp 0).and ((hf g hg).eventually_le_const hb)).exists
  exact (not_lt.mpr hn) (Nat.findGreatest_spec (Nat.zero_le n) h0)

theorem ae_zero (μ : Measure Θ) (F : ℕ → ℕ → Θ → ℝ≥0∞)
    (hm : ∀ k n, Measurable (F k n))
    (hf : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun n => ∫⁻ x, F (k n) n x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, (⨅ k, liminf (fun n => F k n x) atTop) = 0 := by
  have hg : Measurable (fun x => ⨅ k, liminf (fun n => F k n x) atTop) :=
    Measurable.iInf fun k => Measurable.liminf (hm k)
  apply (lintegral_eq_zero_iff hg).mp
  refine le_bot_iff.mp ?_
  change _ ≤ (0:ℝ≥0∞)
  rw [← diagonal_zero (fun k n => ∫⁻ x, F k n x ∂μ) hf]
  refine le_iInf fun k => le_trans (lintegral_mono ?_) (lintegral_liminf_le (hm k))
  exact fun x => iInf_le (fun j => liminf (fun n => F j n x) atTop) k

/-- A sequence cannot have success probability tending to one at every
fixed positive tolerance on any set of positive prior mass. Only eventual
measurability is needed, so small graph sizes may be inadmissible. -/
theorem ae_inconsistent (μ : Measure Θ) (F : ℕ → ℝ → Θ → ℝ≥0∞)
    (hm : ∀ᶠ n in atTop, ∀ r : ℝ, Measurable (F n r))
    (hf : ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ x, F n (ε n) x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ¬∀ r : ℝ, 0 < r → Tendsto (fun n => F n r x) atTop (𝓝 1) := by
  let w := fun k : ℕ => 1 / ((k:ℝ)+1)
  have hw : ∀ k, 0 < w k := by intro k; unfold w; positivity
  have hw' : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let G := fun k n => if Measurable (F n (w k)) then F n (w k) else 0
  have hm' (k n : ℕ) : Measurable (G k n) := by
    unfold G
    split
    · assumption
    · exact measurable_zero
  have hg : ∀ᵐ x ∂μ, (⨅ k, liminf (fun n => G k n x) atTop) = 0 := by
    apply ae_zero μ G hm'
    intro k hk
    refine (hf (w ∘ k) (fun n => hw _) (hw'.comp hk)).congr' ?_
    filter_upwards [hm] with n hn
    simp only [Function.comp_apply,G,ite_eq_left (hn _)]
  filter_upwards [hg] with x hx
  intro h
  have he (k : ℕ) : liminf (fun n => G k n x) atTop = 1 := by
    refine Tendsto.liminf_eq ((h (w k) (hw k)).congr' ?_)
    filter_upwards [hm] with n hn
    rw [show G k n = F n (w k) from ite_eq_left (hn _)]
  simp [he] at hx

end GraphClustering.Inference
end
