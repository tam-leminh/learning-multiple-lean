module

public import CouplingDecay

/-! Error constant uniform over all dimensions in the prescribed range and all matrices meeting Lemma 22. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {P t v C L D α u η q R : ℝ} {n M : ℕ} {T : ℕ → ℝ}


def width (R : ℝ) := exp (-R/3)
def rate (R : ℝ) := exp (-R/4)

def coefficient (C u : ℝ) :=
  4*scoreConstant C*4^5 + 72/u^2 + 576*scoreConstant C/u^2

theorem score_nonneg (hC : 1 ≤ C) : 0 ≤ scoreConstant C :=
  Diag.constant_nonneg ((one_le_exp_iff.mpr (zero_le_one.trans hC)).trans (le_max_left _ _))

theorem coefficient_pos (hC : 1 ≤ C) (hu : 0 < u) : 0 < coefficient C u := by
  have := score_nonneg hC
  unfold coefficient
  positivity

theorem perturb_cost (hu : 0 < u) (hη : 0 < η) :
    exp (-(u^2)/(18*η^2)) ≤ (18*η^2)/u^2 := by
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have ht : 0 ≤ 18*η^2/u^2 := by positivity
  have h : u^2/(18*η^2) ≤ exp (u^2/(18*η^2)) := by linarith [add_one_le_exp (u^2/(18*η^2))]
  calc
    _ = (18*η^2/u^2)*(u^2/(18*η^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h ht

theorem widths (h : 0 ≤ R) :
    exp (-(3/2)*R) * exp (R/4)^2 / width R^2 ≤ rate R ∧
    exp (R/4) * width R^2 ≤ rate R ∧ exp (R/4) * exp (-(3/2)*R) ≤ rate R := by
  unfold width rate
  simp only [← exp_natCast_mul,← exp_add,← exp_sub,exp_le_exp,Nat.cast_ofNat]
  constructor
  · linarith
  constructor <;> linarith

theorem cost_rate (hC : 1 ≤ C) (hu : 0 < u) (hr : 0 ≤ R) (hq : 0 ≤ q)
    (hq' : q ≤ exp (R/4)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ exp (-(3/2)*R)) :
    cost C q a (width R) u ≤ coefficient C u * rate R := by
  have hD := score_nonneg hC
  have hp : 0 < width R := exp_pos _
  obtain ⟨h1,h2,h3⟩ := widths hr
  rw [cost,coefficient,add_mul,add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · calc
      _ = 4*scoreConstant C*4^5 * (a*q^2/width R^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by gcongr) h1) (by positivity)
  · calc
      _ ≤ 4*q*(18*width R^2/u^2) :=
        mul_le_mul_of_nonneg_left (perturb_cost hu hp) (by positivity)
      _ = 72/u^2 * (q*width R^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by gcongr) h2) (by positivity)
  · calc
      _ = 576*scoreConstant C/u^2 * (q*a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by gcongr) h3) (by positivity)

end GraphClustering.Coupling
end
