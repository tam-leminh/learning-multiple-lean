module

public import PathExpansionTransfer
public import Mathlib.MeasureTheory.Measure.Real

/-! The two probability laws with any shared conditional experiment. -/

@[expose] public section
noncomputable section
open Finset Real Filter MeasureTheory
open scoped ENNReal
namespace GraphClustering.Path
open Degree

variable {ℓ n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

abbrev Conditional (ℓ n : ℕ) (Ω : Type*) [MeasurableSpace Ω] :=
  (Fin n → Label ℓ) → Graph n → (Fin n → Fin ℓ) → Measure Ω

def experiment (μ : JointTest ℓ n) (Q : Conditional ℓ n Ω) : Measure Ω :=
  ∑ x, ∑ g, ∑ h, ENNReal.ofReal (μ x g h) • Q x g h


variable {μ : JointTest ℓ n}

private theorem experiment_apply (hμ : ∀ x g h, 0 ≤ μ x g h) (Q : Conditional ℓ n Ω)
    [∀ x g h, IsProbabilityMeasure (Q x g h)] (E : Set Ω) :
    experiment μ Q E = ENNReal.ofReal (Expect μ (fun x g h => (Q x g h).real E)) := by
  have ht (x g h) : 0 ≤ μ x g h * (Q x g h).real E :=
    mul_nonneg (hμ x g h) measureReal_nonneg
  simp only [experiment, sum_apply, smul_apply, smul_eq_mul, Expect]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => sum_nonneg fun g _ => sum_nonneg fun h _ => ht x g h)]
  apply sum_congr rfl
  intro x _
  rw [ENNReal.ofReal_sum_of_nonneg (fun g _ => sum_nonneg fun h _ => ht x g h)]
  apply sum_congr rfl
  intro g _
  rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => ht x g h)]
  apply sum_congr rfl
  intro h _
  rw [ENNReal.ofReal_mul (hμ x g h), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Any common conditional distribution extends the finite law to a
probability measure, including arbitrary conditional loading laws. -/
theorem experiment_probability (hμ : ∀ x g h, 0 ≤ μ x g h)
    (h1 : ∑ x, ∑ g, ∑ h, μ x g h = 1)
    (Q : Conditional ℓ n Ω) [∀ x g h, IsProbabilityMeasure (Q x g h)] :
    IsProbabilityMeasure (experiment μ Q) := by
  constructor
  rw [experiment_apply hμ]
  simp only [Expect, probReal_univ, mul_one, h1, ENNReal.ofReal_one]

theorem experiment_real (hμ : ∀ x g h, 0 ≤ μ x g h) (Q : Conditional ℓ n Ω)
    [∀ x g h, IsProbabilityMeasure (Q x g h)] (E : Set Ω) :
    (experiment μ Q).real E = Expect μ (fun x g h => (Q x g h).real E) := by
  rw [measureReal_def, experiment_apply hμ, ENNReal.toReal_ofReal]
  exact sum_nonneg fun x _ => sum_nonneg fun g _ => sum_nonneg fun h _ =>
    mul_nonneg (hμ x g h) measureReal_nonneg


/-- Comparison of finite tests is stable under the addition of a shared
conditional probability kernel. The output space can retain all finite inputs. -/
theorem experiment_comparison {ν : JointTest ℓ n}
    (hμ : ∀ x g h, 0 ≤ μ x g h) (hν : ∀ x g h, 0 ≤ ν x g h)
    {a b : ℝ} (ht : ∀ F : JointTest ℓ n, (∀ x g h, F x g h ∈ Set.Icc (0:ℝ) 1) →
      Expect μ F ≤ a + b * Expect ν F)
    (Q : Conditional ℓ n Ω) [∀ x g h, IsProbabilityMeasure (Q x g h)] (E : Set Ω) :
    (experiment μ Q).real E ≤ a + b * (experiment ν Q).real E := by
  rw [experiment_real hμ, experiment_real hν]
  exact ht _ fun _ _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩

end GraphClustering.Path
end
