module

public import ReferenceAverage

/-! Comparing the shared simple graph with the full pairing average. -/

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


theorem weighted_le [NeZero ℓ] (h : PairParams P Q ρ A S δ M)
    (d : Fin n → ℕ) (F : GraphTest n ℓ) {u : ℝ≥0∞}
    (hF : ∀ g, Path.Upper g → degree g = d → ∀ a, F g a x z j t ≤
      u * ENNReal.ofReal (edgeProd P.τ (marks x) g * edgeProd Q.τ (marks j) g)) :
    weighted P d F x z j t ≤ u * ENNReal.ofReal
      (pairAvg (pairs d) d (marks x) j P.τ Q.τ) := by
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (simpleAvg_prod h.pos h.left h.right (pairs d) d (marks x) j)) u)
  rw [ENNReal.ofReal_sum_of_nonneg (fun g _ => mul_nonneg (simpleAvg_nonneg _ _ _)
    (mul_nonneg (edgeProd_pos h.pos h.left _ _).le (edgeProd_pos h.pos h.right _ _).le)),mul_sum]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : Path.Upper g ∧ degree g = d
  · rw [ENNReal.ofReal_mul (simpleAvg_nonneg _ _ _),mul_left_comm]
    apply mul_le_mul_right
    refine le_trans (sum_le_sum fun a _ => mul_le_mul_right (hF g hg.1 hg.2 a)
      (ENNReal.ofReal (auxiliary P.η g a))) ?_
    rw [← sum_mul,auxiliary_sum P,one_mul]
  · simp [simpleAvg_zero hg]

def window (P : Population ℓ) (d : Fin n → ℕ) (δ R K L : ℝ)
    (x : Fin n → Label ℓ) (z : Fin n → ℝ) : Prop :=
  0 < size d ∧ (size d:ℝ) ≤ L*n ∧ |(size d:ℝ)-n*P.D| ≤ K*√n ∧
  |signalSum P x| ≤ R*(K*√n) ∧ allowed P.η P d (9*(K*√n)) (K/√δ) x z

theorem window_ratio [NeZero ℓ] (h : Regime P n R) (hd : 0 < δ) (hD : δ ≤ P.D)
    (hg : Path.Upper g) (hw : window P (degree g) δ R K L x z) :
    ratio P.η P.τ x g ≤ ratioCost δ R K L :=
  ratio_le h hd hD hg hw.2.1 hw.2.2.1 hw.2.2.2.1

theorem window_pass [NeZero ℓ] (h : Regime P n R) (hd : 0 < δ) (hD : 2*δ ≤ P.D)
    (hL : P.D+δ ≤ L) (hK : 0 ≤ K) (hn : K*√n ≤ δ*n) {v : Vertex n ℓ}
    (hv : pass h.valid (K*√n) v) :
    window P (deg v) δ R K L v.1.1 v.2 := by
  have hs := pass_stats h.valid (by positivity) hv
  have hp := h.pos
  obtain ⟨hl,hb⟩ := hs.balanced hd hD hn hK
  have ht : (0:ℝ) < size (deg v) := (show (0:ℝ) < δ*n by positivity).trans_le hl
  refine ⟨by exact_mod_cast ht,?_,hs.total,hs.weighted,hs.good,hb⟩
  linarith only [hn,(abs_le.mp hs.total).2,
    mul_le_mul_of_nonneg_right hL (show (0:ℝ) ≤ n by positivity)]

def graphMult (P : Population ℓ) (g : Graph n) (x : Fin n → Label ℓ) :=
  ENNReal.ofReal (ratio P.η P.τ x g) * ENNReal.ofReal (edgeProd P.τ (marks x) g)

def supported (P Q : Population ℓ) (δ R K L b : ℝ) (u : ℝ≥0∞) (F : GraphTest n ℓ) :=
  ∀ g, Path.Upper g → ∀ a x z j t,
    F g a x z j t ≤ if window P (degree g) δ R K L x z ∧ window Q (degree g) δ R K L j t then
      graphMult P g x * graphMult Q g j *
        (ENNReal.ofReal (exp (interactionSum (root z) b (marks x) j t)) * u) else 0

structure Ready (P Q : Population ℓ) (n : ℕ) (ρ A S δ M R K : ℝ) : Prop
    extends PairParams P Q ρ A S δ M where
  first : Regime P n R
  second : Regime Q n R
  mean_lower : δ ≤ P.D
  K_nonneg : 0 ≤ K
  self : Q = P → (n:ℝ)+3*(9*(K*√n)) ≤ n*S
  error : height ρ A*(9*(K*√n)) ≤ loss P.η P.triple Q.triple A/2*n

theorem same_D (h : Q.η = P.η) : Q.D = P.D := by rw [← P.mean_eq,← Q.mean_eq,h]

theorem graphMult_le [NeZero ℓ] (h : Regime P n R) (hd : 0 < δ) (hD : δ ≤ P.D)
    (hg : Path.Upper g) (hw : window P (degree g) δ R K L x z) :
    graphMult P g x ≤ ENNReal.ofReal (ratioCost δ R K L) *
      ENNReal.ofReal (edgeProd P.τ (marks x) g) :=
  mul_le_mul_left (ENNReal.ofReal_le_ofReal (window_ratio h hd hD hg hw)) _

theorem weighted_vanish [NeZero ℓ] (h : Ready P Q n ρ A S δ M R K)
    {u : ℝ≥0∞} {F : GraphTest n ℓ} (hF : supported P Q δ R K L b u F)
    (hw : ¬(window P d δ R K L x z ∧ window Q d δ R K L j t)) :
    weighted P d F x z j t = 0 := by
  apply nonpos_iff_eq_zero.mp
  refine le_trans (weighted_le h.toPairParams d F (u := 0) ?_) (by simp)
  intro g hg he a
  refine (hF g hg a x z j t).trans ?_
  simp [he,hw]

theorem weighted_restrict [NeZero ℓ] (h : Ready P Q n ρ A S δ M R K)
    {u : ℝ≥0∞} {F : GraphTest n ℓ} (hF : supported P Q δ R K L b u F)
    (d : Fin n → ℕ) (x : Fin n → Label ℓ) (z : Fin n → ℝ)
    (j : Fin n → Label ℓ) (t : Fin n → ℝ) :
    weighted P d F x z j t ≤ (u * ENNReal.ofReal (ratioCost δ R K L)^2) *
      retained P.η Q d (9*(K*√n)) (K/√δ) (marks x) (pairs d) P.τ b (root z) j t := by
  by_cases hw : window P d δ R K L x z ∧ window Q d δ R K L j t
  · have ha := hw.2.2.2.2.2
    rw [h.same] at ha
    rw [retained,ite_eq_left ha,ENNReal.ofReal_mul' (exp_pos _).le]
    let W := u * ENNReal.ofReal (ratioCost δ R K L)^2
    let H := ENNReal.ofReal (exp (interactionSum (root z) b (marks x) j t))
    refine le_trans (weighted_le h.toPairParams d F (u := W*H) ?_) (by
      unfold W H; exact le_of_eq (mul_right_comm _ _ _ |>.trans (mul_assoc _ _ _)))
    intro g hg he a
    refine (hF g hg a x z j t).trans ?_
    subst d
    rw [ite_eq_left hw,ENNReal.ofReal_mul (edgeProd_pos h.pos h.left _ _).le]
    have h₁ := graphMult_le h.first h.pos h.mean_lower hg hw.1
    have h₂ := graphMult_le h.second h.pos (h.mean_lower.trans_eq (same_D h.same).symm) hg hw.2
    refine (mul_le_mul_left (mul_le_mul' h₁ h₂) _).trans_eq ?_
    unfold W H
    rw [sq]
    ac_rfl
  · rw [weighted_vanish h hF hw]
    exact zero_le

end GraphClustering.Reference
end
