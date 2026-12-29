module

public import ReferenceSecond

/-! A common positive contribution from degree one and a lower bound for the self product. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}
open GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Empirical
variable {P Q : Population ℓ} {x : Fin n → Label ℓ} {τ K L B : ℝ}
open MeasureTheory
variable {A S ρ M b : ℝ} {j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {T l₀ : ℝ} {e e' : Triple ℓ}


theorem vertex_one [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) : 1 ≤ vertexProduct η e e := by
  have hv := (vertexProduct_bounds hδ hη he he).1
  have hq := q_sum hδ hη he
  have hu := (hv.sub (hq.mul_left 2)).add (mass_hasSum hη)
  have hn := hu.nonneg fun k => by
    have hp := mul_nonneg (mass_pos hδ hη k).le (sq_nonneg (Degree.avg η e.1 k-1))
    linarith only [hp]
  linarith

def lowerMoment (δ T : ℝ) := exp (-T)*δ/8

theorem mass_one_lower [NeZero ℓ] {δ₀ : ℝ} (h₀ : 0 < δ₀) (hη : InBox δ₀ T η)
    (hd : 0 < δ) (hl : ∀ i, δ ≤ η.2 i) (he : Admissible η τ B e) :
    lowerMoment δ T ≤ mass η 1 * Degree.avg η e.2.1 1 := by
  rw [mass_mul_avg h₀ hη]
  refine le_trans (b := exp (-T)*δ * ∑ i, η.1 i * e.2.1 i) ?_ ?_
  · rw [lowerMoment,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left he.avg_min (by positivity)
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hp : exp (-T)*δ ≤ phi (η.2 i) 1 := by
      simp only [phi,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
      gcongr
      · exact hη.rate_le i
      · exact hl i
    rw [← mul_assoc,mul_comm _ (η.1 i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (h₀.le.trans (hη.weight i))) (he.r_nonneg i)

def lowerJ (δ T : ℝ) := lowerMoment δ T ^ 2 / T

theorem lowerJ_pos (hd : 0 < δ) (ht : 0 < T) : 0 < lowerJ δ T := by
  unfold lowerJ lowerMoment
  positivity

theorem endpoint_lower [NeZero ℓ] {δ₀ : ℝ} (h₀ : 0 < δ₀) (hη : InBox δ₀ T η)
    (hd : 0 < δ) (hl : ∀ i, δ ≤ η.2 i) (hD : mean η ≤ T)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    lowerJ δ T ≤ endpointProduct η e e' := by
  have hp := (mean_pos h₀ hη).trans_le hD
  have hm := mass_pos h₀ hη 1
  have hq : mass η 1 ≤ 1 := by
    have hu := mass_hasSum hη
    exact (hu.summable.le_tsum 1 (fun k _ => (mass_pos h₀ hη k).le)).trans_eq hu.tsum_eq
  have hx := mass_one_lower h₀ hη hd hl he
  have hy := mass_one_lower h₀ hη hd hl he'
  have ha : 0 ≤ lowerMoment δ T := by unfold lowerMoment; positivity
  have hb := mul_le_of_le_one_left (avg_nonneg h₀ hη he'.r_nonneg 1) hq
  have hc := mul_le_mul hx (hy.trans hb) ha (ha.trans hx)
  have ht := endpoint_sum h₀ hη he he'
  rw [lowerJ,div_le_iff₀' hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (endpointProduct_bounds h₀ hη he he').2.1)
  refine le_trans ?_ ((ht.summable.le_tsum 1 (fun k _ => ?_)).trans_eq ht.tsum_eq)
  · simpa only [Nat.cast_one,mul_one,crossR,← mul_assoc,sq] using hc
  · exact mul_nonneg (mul_nonneg (mass_pos h₀ hη k).le (by positivity))
      (mul_nonneg (avg_nonneg h₀ hη he.r_nonneg k) (avg_nonneg h₀ hη he'.r_nonneg k))

end GraphClustering.Reference
end
