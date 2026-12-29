module

public import CycleDiagBounds
public import CycleFactor

/-! Appendix P, Step 2. Accumulate the costs of individual break
incidences. The factors coming from unbroken mean positions are bounded
once per trace, including when the trace has order M. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset
open scoped Classical

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M p r : ℕ}
  {n L C J : ℝ}

def costConstant (C : ℝ) : ℝ := C^2 * (C^4)^8

theorem costConstant_ge_one (hC : 1 ≤ C) : 1 ≤ costConstant C :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ (one_le_pow₀ hC))

def incidenceCost (k : τ → Order M) (f : Pts k → Pts k)
    (J L n : ℝ) (c : Bool) (a : Pts k) : ℝ :=
  if Break k f c a then
    if f a = a then J * (L * Real.sqrt L) * n^(-(1:ℝ)/6)
    else J * n^(-(1:ℝ)/12)
  else 1

theorem incidence_cost_prod (k : τ → Order M) (f : Pts k → Pts k)
    (J L n : ℝ) :
    (∏ a, incidenceCost k f J L n false a * incidenceCost k f J L n true a) =
      (J * n^(-(1:ℝ)/12))^(ends k f false) *
      (J * (L * Real.sqrt L) * n^(-(1:ℝ)/6))^(ends k f true) := by
  let P (b : Bool) (u : Bool × Pts k) := Break k f u.1 u.2 ∧
    (f u.2 = u.2 ↔ b = true)
  let F := J * (L * Real.sqrt L) * n^(-(1:ℝ)/6)
  let W := J * n^(-(1:ℝ)/12)
  have h (b : Bool) (x : ℝ) :
      x^(ends k f b) = ∏ u : Bool × Pts k, if P b u then x else 1 := by
    rw [← prod_filter, prod_const]
    rfl
  rw [h false W, h true F, ← prod_mul_distrib]
  trans ∏ u : Bool × Pts k, incidenceCost k f J L n u.1 u.2
  · rw [prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  · refine prod_congr rfl fun u _ => ?_
    by_cases hb : Break k f u.1 u.2 <;> by_cases hf : f u.2 = u.2 <;>
      simp [incidenceCost, P, hb, hf, F, W]

theorem incidence_cost_power (hn : 0 < n) (hL : 1 ≤ L) (p r : ℕ) :
    (J * n^(-(1:ℝ)/12))^(4*p) *
      (J * (L * Real.sqrt L) * n^(-(1:ℝ)/6))^(2*r) =
      J^(4*p+2*r) * (L^(3*r) * n^(-((p:ℝ)+r)/3)) := by
  have hpow : (L * Real.sqrt L)^(2*r) = L^(3*r) := by
    rw [pow_mul, mul_pow, Real.sq_sqrt (zero_le_one.trans hL), pow_mul L 3,
      show L^2 * L = L^3 by ring]
  have hexp : (n^(-(1:ℝ)/12))^(4*p) * (n^(-(1:ℝ)/6))^(2*r) =
      n^(-((p:ℝ)+r)/3) := by
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, mul_pow J, hpow, pow_add, ← hexp]
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [DecidableEq τ] in
theorem prod_level_sqrt (hC : 1 ≤ C)
    (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i)) (k : τ → Order M)
    (ht : Fintype.card τ ≤ 2*p) :
    (∏ a : Pts k, Real.sqrt (max 1 |(A a.1).level|)) ≤ (C^2)^p := by
  rw [Fintype.prod_sigma]
  calc
    _ ≤ ∏ _ : τ, C := by
      refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => Real.sqrt_nonneg _) ?_
      intro i _
      simp only [prod_const, card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      rw [Nat.mul_comm, pow_mul, Real.sq_sqrt (zero_le_one.trans (le_max_left 1 _))]
      exact (pow_le_pow_right₀ (le_max_left _ _) (mem_Icc.mp (k i).property).2).trans
        (hA i).level
    _ ≤ _ := by
      rw [prod_const, card_univ, ← pow_mul]
      exact pow_le_pow_right₀ hC ht

theorem cost_total (hC : 1 ≤ C) (hL : 1 ≤ L) (hn : 0 < n)
    (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i))
    (k : τ → Order M) (f : Pts k → Pts k)
    (hp : ends k f false = 4*p) (hr : ends k f true = 2*r)
    (ht : Fintype.card τ ≤ 2*p) (hrp : r ≤ 2*p) :
    (∏ a : Pts k, Real.sqrt (max 1 |(A a.1).level|) *
      (incidenceCost k f (C^4) L n false a * incidenceCost k f (C^4) L n true a)) ≤
      costConstant C ^ p * (L^(3*r) * n^(-((p:ℝ)+r)/3)) := by
  have hL₀ := zero_le_one.trans hL
  rw [prod_mul_distrib, incidence_cost_prod, hp, hr, incidence_cost_power hn hL,
    ← mul_assoc, costConstant, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul (prod_level_sqrt hC A hA k ht) _ (by positivity) (by positivity)
  rw [← pow_mul (C^4) 8 p]
  exact pow_le_pow_right₀ (one_le_pow₀ hC) (by omega)

end GraphClustering.Cycle.Diag
end
