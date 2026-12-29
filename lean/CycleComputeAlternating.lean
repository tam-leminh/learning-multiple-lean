module

public import CycleComputeJacobi

/-! Lemma 31. Column antisymmetry annihilates second derivatives in rank-one directions and bounds the order of all cross contractions. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type} [Fintype σ]


theorem drift_add (a b : σ → ℝ) : drift (a+b) = drift a + drift b := by
  apply LinearMap.ext
  intro P
  simp only [drift_apply, Pi.add_apply, add_smul, sum_add_distrib, LinearMap.add_apply]

theorem drift_comm (a b : σ → ℝ) : Commute (drift a) (drift b) := by
  refine LinearMap.ext fun P => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [drift_apply, map_sum, Derivation.map_smul, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [pderiv_comm, mul_comm]

theorem drift_comm_pd (a : σ → ℝ) (i : σ) (P : Poly σ) :
    pderiv i (drift a P) = drift a (pderiv i P) := by
  simp only [drift_apply, map_sum, Derivation.map_smul, pderiv_comm i]

theorem nil_sum {a b : σ → ℝ} {m n : ℕ} {P : Poly σ}
    (ha : (drift a ^ (m+1)) P = 0) (hb : (drift b ^ (n+1)) P = 0) :
    (drift (a+b) ^ (m+n+1)) P = 0 := by
  rw [drift_add, (drift_comm a b).add_pow, LinearMap.sum_apply]
  apply sum_eq_zero
  intro i _
  rw [← nsmul_eq_mul', LinearMap.smul_apply]
  suffices h : ((drift a ^ i) * (drift b ^ (m+n+1-i))) P = 0 by rw [h, smul_zero]
  by_cases h : m+1 ≤ i
  · have hi : drift a ^ i = drift a ^ (i-(m+1)) * drift a ^ (m+1) := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [((drift_comm a b).pow_pow ..).eq, hi, mul_apply_eq_comp, mul_apply_eq_comp, ha,
      map_zero, map_zero]
  · have hi : drift b ^ (m+n+1-i) = drift b ^ (m+n+1-i-(n+1)) * drift b ^ (n+1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hi, mul_apply_eq_comp, mul_apply_eq_comp, hb, map_zero, map_zero]

omit [Fintype σ] in
theorem poly_eq_zero_of_neg {P : Poly σ} (h : P = -P) : P = 0 := by
  have he : (2:ℝ) • P = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

variable {α : Type} {P : Poly (α × α)}

theorem Alternating.pd (h : Alternating P) (i : α × α) : Alternating (pderiv i P) := by
  intro a b c d
  rw [pderiv_comm (c,d) i, pderiv_comm (a,b) i, h a b c d, map_neg, pderiv_comm i,
    pderiv_comm i]

theorem Alternating.sq (h : Alternating P) (i j : α) :
    pderiv (i,j) (pderiv (i,j) P) = 0 :=
  poly_eq_zero_of_neg (h i j i j)

variable [Fintype α]

theorem Alternating.drift (h : Alternating P) (x : α × α → ℝ) :
    Alternating (drift x P) := by
  intro a b c d
  rw [drift_comm_pd, drift_comm_pd, h a b c d, map_neg, drift_comm_pd, drift_comm_pd]

def outer (u v : α → ℝ) (e : α × α) : ℝ := u e.1 * v e.2

theorem Alternating.rank_one (h : Alternating P) (u v : α → ℝ) :
    (Compute.drift (outer u v) ^ 2) P = 0 := by
  rw [pow_two, mul_apply_eq_comp]
  apply poly_eq_zero_of_neg
  simp only [drift_apply, Fintype.sum_prod_type, outer, map_sum, Derivation.map_smul,
    smul_smul, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_comm (f := fun b c => ∑ d, -((u c * v d * (u a * v b)) •
    pderiv (c,d) (pderiv (a,b) P)))]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun b _ => by
    rw [h c d a b, smul_neg, show u c * v d * (u a * v b) = u c * v b * (u a * v d) by ring]

end GraphClustering.Cycle.Compute
end
