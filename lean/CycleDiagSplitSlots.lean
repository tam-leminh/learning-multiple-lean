module

public import CycleDiagSplit

/-! Appendix P. Distribute the trace normalization evenly among
its positions. The mean amplitude cancels the dimensional factor at
each fixed point. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset Real

variable {M : ℕ} {τ ι κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype κ]

theorem prod_fixedCount_slots (k : τ → Order M) (f : Pts k → Pts k)
    (ν : τ → ℝ) {N : ℝ} (hN : 0 < N) :
    (∏ i, (√(N * ν i)) ^ fixedCount k f i / N ^ (k i).val) =
      ∏ a : Pts k, if f a = a then √(ν a.1) else N ^ (-(1:ℝ)/2) := by
  rw [Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  have hscale : N ^ (k i).val = ∏ _ : Slot (k i).val, √N := by
    simp only [prod_const, card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    rw [Nat.mul_comm, pow_mul, sq_sqrt hN.le]
  rw [fixedCount, ← prod_const, prod_filter, hscale, ← prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : f ⟨i,j⟩ = ⟨i,j⟩
  · rw [ite_eq_left h, ite_eq_left h, sqrt_mul hN.le, mul_comm,
      mul_div_cancel_right₀ _ (sqrt_pos.mpr hN).ne']
  · rw [ite_eq_right h, ite_eq_right h, neg_div, rpow_neg hN.le, sqrt_eq_rpow, one_div]

variable [DecidableEq ι] [DecidableEq κ]

theorem raw_eq_netSum_slots (A : τ → Coordinate ι κ) (k : τ → Order M)
    (f : Pts k → Pts k) (hN : 0 < cycleScale ι κ) :
    raw A k f =
      (∏ a : Pts k, if f a = a then √(A a.1).ν else cycleScale ι κ ^ (-(1:ℝ)/2)) *
      netSum Sigma.fst (mate k false) f (reps k false) (fun i => (A i).H) (fun i => (A i).X) *
      netSum Sigma.fst (mate k true) f (reps k true)
        (fun _ => (1 : Matrix κ κ ℝ)) (fun i => (A i).U) := by
  rw [raw_eq_netSum, prod_fixedCount_slots k f (fun i => (A i).ν) hN, mul_comm, mul_assoc]

end GraphClustering.Cycle.Diag
end
