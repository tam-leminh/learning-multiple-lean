module

public import EmpiricalClose

/-! The three conditional loading moments and the unweighted degree count. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Path
open scoped ENNReal
variable {i j : Fin n} {P : Population ℓ} {k : ℕ}
open ProbabilityTheory
variable {K ε : ℝ}
open GraphClustering.Pressure
variable {p q : ℕ → ℝ} {d : Fin n → ℕ} {w : Fin n → ℝ}


theorem moment_bound {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (√2)) (r : ℕ) (hr : r ≤ 4) :
    |t^r| ≤ 8 := by
  rw [abs_of_nonneg (pow_nonneg ht.1 _)]
  refine (pow_le_pow_left₀ ht.1 ht.2 r).trans ?_
  refine (pow_le_pow_right₀ (by norm_num : 1 ≤ √2) hr).trans ?_
  rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
  norm_num

def powerTest (ℓ r : ℕ) (hr : r ≤ 4) : Test ℓ where
  val _ t := (√t)^r
  cont _ := by fun_prop
  bound _ _ ht := moment_bound ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt ht.2⟩ r hr

def pMoment (P : Population ℓ) (r k : ℕ) := ∫ y, y^r ∂given P k

theorem power_rate [NeZero ℓ] (P : Population ℓ) (r : ℕ) (hr : r ≤ 4) :
    (powerTest ℓ r hr).rate P = fun k => mass P.η k * pMoment P r k := by
  obtain ⟨δ,B,hδ,hη,_⟩ := P.common_box P
  ext k
  rw [Test.rate,target,Fintype.sum_prod_type,pMoment,integral_given hδ hη k (by fun_prop),
    mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,posterior,mul_div_cancel₀ _ (mass_pos hδ hη k).ne',Fintype.sum_bool]
  simp only [Test.avg,powerTest,labelWeight]
  ring

theorem power_le [NeZero ℓ] (P : Population ℓ) (r : ℕ) (hr : r ≤ 4) (k : ℕ) :
    |pMoment P r k| ≤ 8 := by
  obtain ⟨δ,B,hδ,hη,_⟩ := P.common_box P
  have := given_prob hδ hη k
  rw [pMoment,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const ((given_support P k).mono fun y hy =>
    show ‖y^r‖ ≤ 8 by rw [Real.norm_eq_abs]; exact moment_bound hy _ hr)).trans_eq (by simp)

theorem count_close {v : Vertex n ℓ} (h : (unit ℓ).close P ε v) :
    Close (deg v) (fun _ => 1) (mass P.η) ε := by
  rw [← unit_rate]
  exact h

theorem power_close [NeZero ℓ] {v : Vertex n ℓ} (h₀ : (unit ℓ).close P ε v)
    (r : ℕ) (hr : r ≤ 4) (h : (powerTest ℓ r hr).close P ε v) :
    Close (deg v) (fun i => root v.2 i ^ r - pMoment P r (deg v i)) (fun _ => 0) (9*ε) := by
  rw [Test.close,power_rate] at h
  exact centered_close h (count_close h₀) (power_le P r hr)

theorem powers_good [NeZero ℓ] {v : Vertex n ℓ} (hε : 0 ≤ ε)
    (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) (h₀ : (unit ℓ).close P ε v)
    (h₁ : (powerTest ℓ 1 (by decide)).close P ε v)
    (h₂ : (powerTest ℓ 2 (by decide)).close P ε v)
    (h₄ : (powerTest ℓ 4 (by decide)).close P ε v) :
    Good P.η (given P) (deg v) (root v.2) (9*ε) := by
  refine ⟨fun i => ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (hv i).2⟩,
    close_mono (count_close h₀) (by linarith),?_,power_close h₀ _ _ h₂,power_close h₀ _ _ h₄⟩
  simpa only [pMoment,pow_one,Pressure.first] using power_close h₀ _ _ h₁

end GraphClustering.Empirical
end
