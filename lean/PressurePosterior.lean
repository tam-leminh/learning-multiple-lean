module

public import PressureMesh
public import Population
public import PairVertex

/-! The law of the square root of the loading conditional on a reference degree. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.Degree GraphClustering.PairTest
open scoped ENNReal
variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {P : Population ℓ}
variable {d : Fin n → ℕ} {v : Fin n → ℝ}


def mark (P : Population ℓ) (i : Fin ℓ) := (P.b i).map Real.sqrt
def given (P : Population ℓ) (k : ℕ) :=
  ∑ i, ENNReal.ofReal (posterior P.η k i) • mark P i

instance mark_prob (P : Population ℓ) (i : Fin ℓ) : IsProbabilityMeasure (mark P i) :=
  (Measure.isProbabilityMeasure_map_iff Real.continuous_sqrt.measurable.aemeasurable).mpr
    inferInstance

theorem mark_support (P : Population ℓ) (i : Fin ℓ) : supported (mark P i) :=
  (ae_map_iff Real.continuous_sqrt.measurable.aemeasurable measurableSet_Icc).mpr
    ((P.support i).mono fun _ ht => ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt ht.2⟩)

theorem given_support (P : Population ℓ) (k : ℕ) : supported (given P k) := by
  unfold supported given
  rw [ae_iff,sum_apply]
  exact sum_eq_zero fun i _ => by rw [smul_apply,smul_eq_mul,ae_iff.mp (mark_support P i),mul_zero]

variable [NeZero ℓ]

theorem given_prob (hδ : 0 < δ) (hη : InBox δ R P.η) (k : ℕ) :
    IsProbabilityMeasure (given P k) := by
  constructor
  simp only [given,sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (posterior_pos hδ hη k i).le),
    posterior_sum hδ hη,ENNReal.ofReal_one]

theorem integral_given (hδ : 0 < δ) (hη : InBox δ R P.η) (k : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂given P k = ∑ i, posterior P.η k i * ∫ y, f (√y) ∂P.b i := by
  rw [given,integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (posterior_pos hδ hη k i).le,
      smul_eq_mul,mark,integral_map Real.continuous_sqrt.measurable.aemeasurable
        hf.aestronglyMeasurable]
  · exact fun i _ => (loading_integrable (mark_support P i) hf).smul_measure
      ENNReal.ofReal_ne_top

theorem given_laws (hδ : 0 < δ) (hη : InBox δ R P.η) :
    Laws P.η P.triple (given P) := by
  refine ⟨given_prob hδ hη,given_support P,?_,?_⟩
  · exact fun k => integral_given hδ hη k (f := fun y => y) continuous_id
  · intro k
    rw [second,integral_given hδ hη k (by fun_prop),Degree.avg]
    refine sum_congr rfl fun i _ => congrArg (fun t : ℝ => posterior P.η k i * t) ?_
    exact integral_congr_ae ((P.support i).mono fun _ ht => Real.sq_sqrt ht.1)

theorem given_same_laws (hδ : 0 < δ) (hη : InBox δ R η) (hP : P.η = η) :
    Laws η P.triple (given P) := by
  subst η
  exact given_laws hδ hη

omit [NeZero ℓ] in
theorem mark_integrable (P : Population ℓ) (i : Fin ℓ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun y => f (√y)) (P.b i) := by
  have h := (hf.comp Real.continuous_sqrt).continuousOn.integrableOn_compact
    (μ := P.b i) (isCompact_Icc (a := (0:ℝ)) (b := 2))
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (P.support i)] at h
  exact h

end GraphClustering.Pressure
end
