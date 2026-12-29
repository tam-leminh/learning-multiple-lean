module

public import PathWalkAuxCells

/-! Integrate a graph statistic that may use the entire auxiliary table.
The cell formula keeps the same auxiliary law for every graph. Only the
upper triangular graphs need integrability assumptions. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk

open MeasureTheory Degree GraphClustering.Path.Basis Finset
open scoped ENNReal

variable {n ℓ : ℕ} {η : Param ℓ} {Q : Fin ℓ → Measure ℝ} {δ R τ : ℝ}
    [NeZero ℓ] [∀ i, IsProbabilityMeasure (Q i)]

theorem draw_integral_cell (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (F : (Fin n → Label ℓ) → Graph n → Aux n ℓ → ℝ)
    (x : Fin n → Label ℓ) (g : Graph n) (hm : Measurable (F x g))
    (hi : Upper g → Integrable (F x g) (auxLaw η Q)) :
    Integrable (fun a => F (lbl a) (drawGraph a) (auxAt a))
        ((Measure.pi (drawLaw η τ Q)).restrict (cell x g)) ∧
      (∫ a in cell x g, F (lbl a) (drawGraph a) (auxAt a) ∂Measure.pi (drawLaw η τ Q)) =
        cellMass x g η τ * ∫ u, F x g u ∂auxLaw η Q := by
  let μ := (Measure.pi (drawLaw η τ Q)).restrict (cell x g)
  have he : (fun a => F (lbl a) (drawGraph a) (auxAt a)) =ᵐ[μ]
      fun a => F x g (auxAt a) := by
    unfold μ
    filter_upwards [ae_restrict_mem (cell_measurable x g)] with a ha
    obtain ⟨hx,hg⟩ := (cell_iff x g a).mp ha
    rw [hx,hg]
  have hl := auxAt_map_cell (Q := Q) x g hδ hη ht hn
  constructor
  · have hI : Integrable (F x g) (μ.map auxAt) := by
      unfold μ
      rw [hl]
      by_cases hg : Upper g
      · exact (hi hg).smul_measure ENNReal.ofReal_ne_top
      · simp [cellMass_zero x g η τ hg]
    exact (hI.comp_measurable auxAt_measurable).congr he.symm
  · rw [integral_congr_ae he,
      ← integral_map auxAt_measurable.aemeasurable hm.aestronglyMeasurable,
      hl, integral_smul_measure, ENNReal.toReal_ofReal (cellMass_nonneg x g hδ hη ht hn),
      smul_eq_mul]

/-- Integrating out all unused bits leaves the graph law and a single
independent product of posterior and loading tables. -/
theorem draw_integral (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (F : (Fin n → Label ℓ) → Graph n → Aux n ℓ → ℝ)
    (hm : ∀ x g, Measurable (F x g))
    (hi : ∀ x g, Upper g → Integrable (F x g) (auxLaw η Q)) :
    Integrable (fun a => F (lbl a) (drawGraph a) (auxAt a)) (Measure.pi (drawLaw η τ Q)) ∧
      (∫ a, F (lbl a) (drawGraph a) (auxAt a) ∂Measure.pi (drawLaw η τ Q)) =
        avg η τ (fun x g => ∫ u, F x g u ∂auxLaw η Q) := by
  have h (x : Fin n → Label ℓ) (g : Graph n) :=
    draw_integral_cell hδ hη ht hn F x g (hm x g) (hi x g)
  rw [sum_cell_restrict (Measure.pi (drawLaw η τ Q))]
  have hx (x : Fin n → Label ℓ) :
      Integrable (fun a => F (lbl a) (drawGraph a) (auxAt a))
        (∑ g, (Measure.pi (drawLaw η τ Q)).restrict (cell x g)) :=
    integrable_finsetSum_measure.mpr fun g _ => (h x g).1
  refine ⟨integrable_finsetSum_measure.mpr fun x _ => hx x, ?_⟩
  rw [integral_finsetSum_measure (fun x _ => hx x)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum_measure (fun g _ => (h x g).1), edgeAvg, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [(h x g).2, cellMass, mul_assoc]

end GraphClustering.Path.Walk
end
