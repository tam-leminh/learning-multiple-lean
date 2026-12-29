module

public import PathUniformRate
public import PathExpansion

/-! Appendix N, Step 4. Transfer the measurable envelope event, retaining
centering under the comparison law. The independent blocks may contain all
uniform draws used to construct the comparison experiment. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Filter Real MeasureTheory Finset

namespace GraphClustering.Path

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {ν : Measure Ω} {G : ι → Ω → ℝ} {B A : ℝ} {n b : ℕ}
  {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
  {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
  {q : (∀ i, E i) → Ω}

/-- Pull the event back to the independent random inputs used to
draw from ν. Neither the means nor the basis cardinality change. -/
theorem uniform_deletion_image (hq : MeasurePreserving q (Measure.pi μ) ν)
    (hG : ∀ r, Measurable (G r))
    (h : BasisDeletion μ (fun r => G r ∘ q) b A)
    (hb : 0 < b) (hn : 0 < n) (hB : 0 ≤ B) :
    ∃ bad : Set Ω, MeasurableSet bad ∧
      ν.real bad ≤ momentFactor b * (A * B * Fintype.card ι)^(2*b) * (n:ℝ)^(-(b:ℝ)/3) ∧
      ∀ x ∉ bad, ∀ c : ι → ℝ, (∀ r, |c r| ≤ B) →
        |(∑ r, c r * G r x) - ∫ y, ∑ r, c r * G r y ∂ν| ≤ scale n := by
  let bad := {x | scale n ≤ basisEnvelope ν G B x}
  have hm : MeasurableSet bad :=
    measurableSet_le measurable_const (basisEnvelope_measurable hG ν B)
  have hi (r : ι) : Integrable (G r) ν :=
    (hq.integrable_comp (hG r).aestronglyMeasurable).mp (h.integrable hb hn r)
  refine ⟨bad,hm,?_,fun x hx c hc =>
    (basisEnvelope_dominates hi x c hc).trans (le_of_not_ge hx)⟩
  have hint (r : ι) : (∫ z, G r (q z) ∂Measure.pi μ) = ∫ y, G r y ∂ν := by
    have ha : AEStronglyMeasurable (G r) (Measure.map q (Measure.pi μ)) :=
      (hG r).aestronglyMeasurable
    rw [← integral_map hq.measurable.aemeasurable ha, hq.map_eq]
  have he : q ⁻¹' bad =
      {z | scale n ≤ basisEnvelope (Measure.pi μ) (fun r => G r ∘ q) B z} := by
    ext z
    simp only [bad, Set.mem_preimage, Set.mem_ofPred_eq, basisEnvelope, Function.comp_apply, hint]
  have hm' : ν.real bad = (Measure.pi μ).real (q ⁻¹' bad) := by
    simp only [measureReal_def, ← Measure.map_apply hq.measurable hm, hq.map_eq]
  rw [hm', he]
  exact uniform_deletion_tail h hb hn hB

open Degree

/-- Simultaneous fluctuations at the manuscript scale, with arbitrary
polynomial failure under the original law. The comparison exponent k is
chosen by (40), then b is chosen before any moment constant A. The same
event works for all choices of the bounded coefficients, with no countability
assumption on that family. For forms of order j take d = 3j. -/
theorem uniform_swap_tail {ℓ : ℕ} [NeZero ℓ] {δ R M : ℝ}
    (hδ : 0 < δ) (hR : δ ≤ R) (hM : 0 < M) :
    ∃ b : ℕ, 0 < b ∧ ∀ (A B K : ℝ) (d : ℕ), 0 ≤ A → 0 ≤ B → 0 ≤ K →
    ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η → |τ| ≤ 1 →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (Q : Conditional ℓ n Ω),
      (∀ x g h, IsProbabilityMeasure (Q x g h)) →
      ∀ (ι : Type*) [Fintype ι] (G : ι → Ω → ℝ),
      (Fintype.card ι:ℝ) ≤ K * (1 + log n)^d → (∀ r, Measurable (G r)) →
      ∀ (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
        [∀ i, IsProbabilityMeasure (μ i)] (q : (∀ i, E i) → Ω),
      MeasurePreserving q (Measure.pi μ) (experiment (swappedMass η τ) Q) →
      BasisDeletion μ (fun r => G r ∘ q) b A →
      ∃ bad : Set Ω, MeasurableSet bad ∧
        (experiment (jointMass η τ) Q).real bad ≤ 18 * (n:ℝ)^(-M) ∧
        ∀ x ∉ bad, ∀ c : ι → ℝ, (∀ r, |c r| ≤ B) →
          |(∑ r, c r * G r x) -
            ∫ y, ∑ r, c r * G r y ∂experiment (swappedMass η τ) Q| ≤ scale n := by
  obtain ⟨k, hk, htransfer⟩ := swap_event (ℓ := ℓ) hδ hR hM
  obtain ⟨b,hb⟩ := exists_nat_gt (3 * (M+k))
  have hb0 : 0 < b := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hb)
  refine ⟨b,hb0,?_⟩
  intro A B K d hA hB hK
  filter_upwards [htransfer, uniform_polylog_rate hA hB hK hb d,
    eventually_gt_atTop 0] with n htr hrate hn
  intro η τ hη ht Ω _ Q hQ ι _ G hcard hG E _ μ _ q hq hdel
  obtain ⟨bad,hbad,htail,hgood⟩ := uniform_deletion_image hq hG hdel hb0 hn hB
  refine ⟨bad,hbad,?_,hgood⟩
  have h := (htr η τ hη ht Ω Q hQ).2.2 bad
  refine h.trans ((add_le_add le_rfl ((mul_le_mul_of_nonneg_left htail
    (rpow_nonneg (Nat.cast_nonneg n) k)).trans (hrate _ hcard))).trans_eq ?_)
  ring

end GraphClustering.Path
end
