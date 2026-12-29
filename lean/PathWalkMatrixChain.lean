module

public import PathWalkDeltaBase

/-! Multiplying one-entry matrices enforces consecutive endpoint matches.
The normalized open and closed functionals supply the two connectors. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk

open Finset PairTest
open scoped Classical

variable {n j ℓ L : ℕ}

def entry (v w : Fin n) (b : ℝ) : Mat n :=
  Matrix.of fun a c => if v = a ∧ w = c then b else 0

private theorem entry_mul (v w u y : Fin n) (b c : ℝ) :
    entry v w b * entry u y c = if w = u then entry v y (b*c) else 0 := by
  ext a d
  rw [Matrix.mul_apply]
  by_cases hw : w = u
  · subst u
    by_cases hv : v = a <;> by_cases hy : y = d <;> simp [entry, hv, hy, ite_mul, mul_ite]
  rw [ite_eq_right hw, Matrix.zero_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : w = i
  · subst i
    simp [entry, Ne.symm hw]
  · simp [entry, hi]

private theorem linked_step (p : Fin (j+1+1) → Seg n L) :
    Linked p ↔ stop (p 0) = start (p 1) ∧ Linked (fun k : Fin (j+1) => p k.succ) := by
  unfold Linked
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_castSucc]

private theorem chain_step (M : Fin (j+1) → Mat n) :
    Basis.chain M = M 0 * Basis.chain (fun k : Fin j => M k.succ) := by
  simp only [Basis.chain, List.ofFn_succ, List.prod_cons]

private theorem chain_entry (p : Fin (j+1) → Seg n L) (b : Fin (j+1) → ℝ) :
    Basis.chain (fun k => entry (start (p k)) (stop (p k)) (b k)) =
      if Linked p then entry (start (p 0)) (stop (p (Fin.last j))) (∏ k, b k) else 0 := by
  induction j with
  | zero => simp [Linked, Basis.chain, List.ofFn_succ]
  | succ j ih =>
    rw [Fin.prod_univ_succ, chain_step, ih (fun i => p i.succ) (fun i => b i.succ), linked_step]
    by_cases h : Linked (fun k : Fin (j+1) => p k.succ)
    · simp only [h, and_true, ite_true, entry_mul, Fin.succ_zero_eq_one, Fin.succ_last]
    · simp [h]

private theorem chain_sum (M : Fin j → Seg n L → Mat n) :
    Basis.chain (fun k => ∑ s, M k s) =
      ∑ p : Fin j → Seg n L, Basis.chain (fun k => M k (p k)) := by
  induction j with
  | zero => simp [Basis.chain]
  | succ j ih =>
    let e := Fin.consEquiv (n := j) (fun _ => Seg n L)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, chain_step, ih (fun k => M k.succ), sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [chain_step]
    simp [e]

def unscaled (v : Vertex n ℓ) (i : Fin n) : ℝ :=
  (if (v.1.1 i).2 then 1 else -1) * Real.sqrt (v.2 i)

private theorem signal_entry (v : Vertex n ℓ) (i : Fin n) :
    vertexSignal v.1.1 v.2 i = unscaled v i / Real.sqrt n := by
  simp only [vertexSignal, signal, unscaled, Real.sqrt_div' _ (Nat.cast_nonneg n), mul_div_assoc]

private theorem functional_entry (opened : Bool) (v : Vertex n ℓ) (a b : Fin n) (c : ℝ) :
    Basis.functional opened v (entry a b c) =
      (if opened then unscaled v a * unscaled v b else if a = b then 1 else 0) * c / n := by
  cases opened with
  | false =>
    change (entry a b c).trace / n = ((if a = b then 1 else 0) : ℝ) * c / n
    by_cases h : a = b
    · subst b
      simp [Matrix.trace, entry]
    simp only [ite_eq_right h, zero_mul, Matrix.trace, Matrix.diag_apply]
    congr 1
    exact sum_eq_zero fun i _ => ite_eq_right fun hp => h (hp.1.trans hp.2.symm)
  | true =>
    change form (entry a b c) (vertexSignal v.1.1 v.2) = unscaled v a * unscaled v b * c / n
    simp only [form, Matrix.mulVec, dotProduct, entry, Matrix.of_apply, ite_mul, zero_mul,
      ite_and, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq, mul_ite, mul_zero,
      signal_entry]
    conv_rhs => rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
    ring

theorem functional_expansion (opened : Bool) (v : Vertex n ℓ)
    (M : Fin (j+1) → Mat n) (f w : Fin (j+1) → Seg n L → ℝ)
    (h : ∀ k, M k = ∑ s, entry (start s) (stop s) (f k s * w k s)) :
    Basis.functional opened v (Basis.chain M) =
      (∑ p : Fin (j+1) → Seg n L, (connector opened p (unscaled v) * ∏ k, f k (p k)) *
        ∏ k, w k (p k)) / n := by
  rw [funext h, chain_sum (fun k s => entry (start s) (stop s) (f k s * w k s)),
    map_sum, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [chain_entry p (fun k => f k (p k) * w k (p k)), connector]
  by_cases hp : Linked p
  · rw [ite_eq_left hp, ite_eq_left hp, functional_entry, prod_mul_distrib, mul_assoc]
  · simp [hp]

end GraphClustering.Path.Walk
end
