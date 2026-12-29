module

public import UniformWalkKnownProgram

/-! With variable rates the program obtains each approximation to the
exponential by arithmetic on a single input coordinate. The resulting
registers are shared across vertices. -/

@[expose] public section
namespace GraphClustering.UniformWalk.Rate

open Degree NetEval
open UniformDyadic (natExpr natExpr_eval natExpr_ops natExpr_safe power power_eval
  power_safe power_ops)
variable {ℓ n j k L p : ℕ}

def base (n j : ℕ) (i : Fin ℓ) : Expr (Fin ℓ) :=
  power (.sub .one (.div (.var i) (natExpr (n^j)))) (n^j)

noncomputable def values (n j : ℕ) (η : Param ℓ) (i : Fin ℓ) :=
  expApprox n j (η.2 i)

theorem base_eval (n j : ℕ) (η : Param ℓ) (i : Fin ℓ) :
    (base n j i).eval η.2 = values n j η i := by
  simp only [base, power_eval, Expr.eval, natExpr_eval, values, expApprox]

theorem base_safe (hn : 0 < n) (j : ℕ) (x : Fin ℓ → ℝ) (i : Fin ℓ) :
    (base n j i).safe x := by
  unfold base
  apply power_safe
  exact ⟨trivial, trivial, natExpr_safe _ _, by rw [natExpr_eval]; positivity⟩

theorem base_ops (n j : ℕ) (i : Fin ℓ) :
    (base n j i).ops = n^j * (2*n^j+6) + 1 := by
  simp only [base,power_ops,Expr.ops,natExpr_ops]
  ring

structure Program (ℓ n j k L : ℕ) where
  rate : Fin ℓ → Expr (Fin ℓ)
  paths : Known.Program ℓ n j k L

def generate (ℓ n j k L : ℕ) : Program ℓ n j k L :=
  ⟨base n j, Known.generate ℓ n j k L⟩

namespace Program
variable (A : Program ℓ n j k L) (η : Param ℓ) (g : Graph n) (t : ℝ)
  (z : Path.Raw.Words n j) (b : Path.Color.Bits n L (n^k) n)

noncomputable def rates := fun i => (A.rate i).eval η.2

noncomputable def run : Path.Mat n := A.paths.run η (A.rates η) g t z b

def Safe : Prop := (∀ i, (A.rate i).safe η.2) ∧ A.paths.Safe η (A.rates η) g t z b

noncomputable def work : ℕ := (∑ i, (A.rate i).ops) + A.paths.work

end Program

theorem rates_eval (n j k L : ℕ) (η : Param ℓ) :
    (generate ℓ n j k L).rates η = values n j η :=
  funext (base_eval n j η)

theorem bits_le (A : Program ℓ n j k L) : bits n j k L ≤ A.work :=
  (Known.bits_le A.paths).trans (Nat.le_add_left _ _)

def bound (ℓ j k p n : ℕ) :=
  ℓ * (n^j * (2*n^j+6) + 1) + Known.bound ℓ j k p n

theorem generate_bound (ℓ j : ℕ) (hp : Path.Color.BitProgram n L k p) :
    (generate ℓ n j k L).work ≤ bound ℓ j k p n := by
  apply Nat.add_le_add _ (Known.generate_bound ℓ j hp)
  simp only [generate,base_ops,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul, le_refl]

open GraphSweepCost in
theorem polynomial (ℓ j k p : ℕ) : ∃ a b : ℕ, ∀ n, bound ℓ j k p n ≤ a*(n+1)^b := by
  obtain ⟨a,b,h⟩ := Known.polynomial ℓ j k p
  have hk : Poly (fun n _ => Known.bound ℓ j k p n) :=
    ⟨a,b,fun n m => (h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
  have hpoly : Poly (fun n _ => bound ℓ j k p n) :=
    ((const ℓ).mul (((rows.pow j).mul (((const 2).mul (rows.pow j)).add
      (const 6))).add (const 1))).add hk
  obtain ⟨c,d,hc⟩ := hpoly
  exact ⟨c,d,fun n => hc n 0⟩

end GraphClustering.UniformWalk.Rate
