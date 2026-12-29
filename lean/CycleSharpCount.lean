module

public import CycleDiagCost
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

def sharpIncidence (k : τ → Order M) (f : Pts k → Pts k)
    (J L n : ℝ) (c : Bool) (a : Pts k) : ℝ :=
  if Break k f c a then
    if f a = a then J * L * n^(-(1:ℝ)/8)
    else J * n^(-(1:ℝ)/8)
  else 1

theorem sharp_incidence_prod (k : τ → Order M) (f : Pts k → Pts k)
    (J L n : ℝ) :
    (∏ a, sharpIncidence k f J L n false a * sharpIncidence k f J L n true a) =
      (J * n^(-(1:ℝ)/8))^(ends k f false) *
      (J * L * n^(-(1:ℝ)/8))^(ends k f true) := by
  let P (b : Bool) (u : Bool × Pts k) := Break k f u.1 u.2 ∧
    (f u.2 = u.2 ↔ b = true)
  let F := J * L * n^(-(1:ℝ)/8)
  let W := J * n^(-(1:ℝ)/8)
  have h (b : Bool) (x : ℝ) :
      x^(ends k f b) = ∏ u : Bool × Pts k, if P b u then x else 1 := by
    rw [← prod_filter, prod_const]
    rfl
  rw [h false W, h true F, ← prod_mul_distrib]
  trans ∏ u : Bool × Pts k, sharpIncidence k f J L n u.1 u.2
  · rw [prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  · refine prod_congr rfl fun u _ => ?_
    by_cases hb : Break k f u.1 u.2 <;> by_cases hf : f u.2 = u.2 <;>
      simp [sharpIncidence, P, hb, hf, F, W]


theorem sharp_power (hn : 0 < n) (p r : ℕ) :
    (J * n^(-(1:ℝ)/8))^(4*p) *
      (J * L * n^(-(1:ℝ)/8))^(2*r) =
      J^(4*p+2*r) * (L^(2*r) * n^(-(p:ℝ)/2-r/4)) := by
  have hexp : (n^(-(1:ℝ)/8))^(4*p) * (n^(-(1:ℝ)/8))^(2*r) =
      n^(-(p:ℝ)/2-r/4) := by
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, mul_pow J, pow_add, ← hexp]
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem sharp_total (hC : 1 ≤ C) (hL : 1 ≤ L) (hn : 0 < n)
    (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i))
    (k : τ → Order M) (f : Pts k → Pts k)
    (hp : ends k f false = 4*p) (hr : ends k f true = 2*r)
    (ht : Fintype.card τ ≤ 2*p) (hrp : r ≤ 2*p) :
    (∏ a : Pts k, Real.sqrt (max 1 |(A a.1).level|) *
      (sharpIncidence k f (C^4) L n false a * sharpIncidence k f (C^4) L n true a)) ≤
      costConstant C ^ p * (L^(2*r) * n^(-(p:ℝ)/2-r/4)) := by
  have hL₀ := zero_le_one.trans hL
  rw [prod_mul_distrib, sharp_incidence_prod, hp, hr, sharp_power hn,
    ← mul_assoc, costConstant, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul (prod_level_sqrt hC A hA k ht) _ (by positivity) (by positivity)
  rw [← pow_mul (C^4) 8 p]
  exact pow_le_pow_right₀ (one_le_pow₀ hC) (by omega)

end GraphClustering.Cycle.Diag
end
