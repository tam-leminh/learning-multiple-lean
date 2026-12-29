module

public import ReferenceDegrees

/-! Reference expectations, with all nonsimple outcomes assigned zero likelihood. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}


def graphMean (η : Param ℓ) (F : Graph n → ℝ≥0∞) :=
  ∑ g, ENNReal.ofReal (graphProb η g) * F g

def simpleMean (d : Fin n → ℕ) (F : Graph n → ℝ≥0∞) :=
  ∑ g, ENNReal.ofReal (simpleAvg (pairs d) d g) * F g

theorem condition (η : Param ℓ) (F : (Fin n → ℕ) → Graph n → ℝ≥0∞) :
    graphMean η (fun g => F (degree g) g) =
      ∑' d, ENNReal.ofReal (dProb η d) * simpleMean d (F d) := by
  simp only [simpleMean,mul_sum]
  unfold graphMean
  rw [← tsum_fintype (L := SummationFilter.unconditional (Graph n)) (fun g => ENNReal.ofReal (graphProb η g) * F (degree g) g)]
  conv_rhs =>
    arg 1; ext d
    rw [← tsum_fintype (L := SummationFilter.unconditional (Graph n))]
  rw [tsum_comm]
  apply tsum_congr
  intro g
  rw [tsum_eq_single (degree g)]
  · rw [graphProb,ENNReal.ofReal_mul (dProb_nonneg _ _),mul_assoc]
  · intro d h
    rw [simpleAvg_zero (fun hc => h hc.2.symm)]
    simp

theorem graphMean_le [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (F : (Fin n → ℕ) → Graph n → ℝ≥0∞) {B : ℝ≥0∞}
    (hF : ∀ d, Even (size d) → simpleMean d (F d) ≤ B) :
    graphMean η (fun g => F (degree g) g) ≤ B := by
  rw [condition]
  refine le_trans (b := ∑' d : Fin n → ℕ, ENNReal.ofReal (dProb η d) * B) ?_ ?_
  · apply tsum_le_tsum
    intro d
    by_cases he : Even (size d)
    · exact mul_le_mul_right (hF d he) _
    · simp [dProb,evenMass,he]
  · rw [ENNReal.tsum_mul_right,dProb_sum hδ hη,one_mul]

theorem graphProb_sum [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (n : ℕ) :
    ∑ g : Graph n, graphProb η g ≤ 1 := by
  rw [← ENNReal.ofReal_le_one,ENNReal.ofReal_sum_of_nonneg (fun g _ => graphProb_nonneg η g)]
  have hu := graphMean_le hδ hη (fun (_ : Fin n → ℕ) _ => 1) (B := 1)
  simp only [graphMean,simpleMean,mul_one] at hu
  refine hu fun d hd => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => simpleAvg_nonneg _ _ g),
    ENNReal.ofReal_le_one]
  exact simpleAvg_sum d (pairs_eq hd)

theorem graphProb_pos [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (hg : Path.Upper g) :
    0 < graphProb η g := by
  have hp : 0 < dProb η (degree g) := by
    have hh := productMass_pos hδ hη (degree g)
    rw [← dProb_eq hδ hη (degree_even hg)] at hh
    exact pos_of_mul_pos_left hh ENNReal.toReal_nonneg
  rw [graphProb,pairs_degree hg,simpleAvg_count hg rfl]
  have hw := ways_pos (degree g)
  positivity

def withRemainder (η : Param ℓ) (o : Option (Graph n)) : ℝ :=
  o.elim (1 - ∑ g : Graph n, graphProb η g) (graphProb η)

theorem reference_prob [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (n : ℕ) :
    (∀ o : Option (Graph n), 0 ≤ withRemainder η o) ∧
      (∑ o : Option (Graph n), withRemainder η o) = 1 := by
  constructor
  · rintro (_ | g)
    · exact sub_nonneg.mpr (graphProb_sum hδ hη n)
    · exact graphProb_nonneg _ _
  · rw [Fintype.sum_option]
    exact sub_add_cancel _ _

end GraphClustering.Reference
end
