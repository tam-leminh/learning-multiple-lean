module
public import CycleDiagChains
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Recover the ordered product of matrices along each path. Taking a
trace closes a loop. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem contract_path (M : Fin s → Matrix ι ι ℝ) (u v : ι → ℝ) :
    contract false M u v = u ⬝ᵥ ((List.ofFn M).prod *ᵥ v) := by
  induction s generalizing u with
  | zero =>
    let e : (Fin 1 → ι) ≃ ι :=
      ⟨fun x => x 0, fun y _ => y, fun x => by ext i; rw [Subsingleton.elim i 0], fun _ => rfl⟩
    rw [contract, ← e.symm.sum_comp]
    simp [e, dotProduct]
  | succ s ih =>
    let e := Fin.consEquiv (n := s+1) (fun _ => ι)
    let N := fun i : Fin s => M i.succ
    rw [contract, ← e.sum_comp, Fintype.sum_prod_type, List.ofFn_succ, List.prod_cons,
      ← mulVec_mulVec, dotProduct]
    refine sum_congr rfl fun a _ => ?_
    change _ = u a * ((M 0 a) ⬝ᵥ ((List.ofFn N).prod *ᵥ v))
    rw [← ih N, contract, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [e, Fin.consEquiv_apply, Bool.false_eq_true, ite_false, Fin.cons_zero,
      ← Fin.succ_last, Fin.cons_succ, ← Fin.succ_castSucc, Fin.castSucc_zero, N]
    ring

theorem contract_loop (M : Fin s → Matrix ι ι ℝ) (u v : ι → ℝ) :
    contract true M u v = (List.ofFn M).prod.trace := by
  let basis (a b : ι) : ℝ := if a = b then 1 else 0
  calc
    _ = ∑ a, contract false M (basis a) (basis a) := by
      unfold contract
      rw [sum_comm (s := (univ : Finset ι))]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul]
      simp [basis, ite_mul, eq_comm]
    _ = _ := by
      simp only [contract_path, Matrix.trace, Matrix.diag_apply]
      refine sum_congr rfl fun a _ => ?_
      simp [dotProduct, Matrix.mulVec, basis, ite_mul, mul_ite]

theorem contract_single (M : Fin 1 → Matrix ι ι ℝ) (u v : ι → ℝ) :
    contract false M u v = u ⬝ᵥ (M 0 *ᵥ v) := by
  simp [contract_path, List.ofFn_succ]

theorem contract_double (M : Fin 2 → Matrix ι ι ℝ) (u v : ι → ℝ) :
    contract true M u v = (M 0 * M 1).trace := by
  simp [contract_loop, List.ofFn_succ]

end GraphClustering.Cycle.Diag
end
