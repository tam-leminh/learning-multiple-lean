module

public import UniformGridSelect
public import UniformFit

/-! One grid program generator for all sample sizes. Its integer inputs determine
the grid enumeration. The class bounds and empirical frequencies are inputs
to the generated program. -/

@[expose] public section
open Finset GraphClustering.NetFit GraphClustering.NetEval GraphClustering.Degree
namespace GraphClustering.UniformGrid

variable {ℓ d n : ℕ}

structure Program (ℓ : ℕ) where
  weight : Fin ℓ → Expr (Input ℓ)
  rate : Fin ℓ → Expr (Input ℓ)

namespace Program

variable (P : Program ℓ)

def basicOnly : Prop := ∀ i, basic (P.weight i) ∧ basic (P.rate i)

noncomputable def work := ∑ i, ((P.weight i).ops + (P.rate i).ops)

def safe (x : Data ℓ) : Prop :=
  ∀ i, (P.weight i).safe (NetFit.read x) ∧ (P.rate i).safe (NetFit.read x)

noncomputable def eval (x : Data ℓ) : Param ℓ :=
  (fun i => (P.weight i).eval (NetFit.read x), fun i => (P.rate i).eval (NetFit.read x))

end Program

variable [NeZero ℓ]

/-- The generated expressions contain only variable reads, zero, one,
field operations, and comparisons. There are no real literal nodes. -/
def program (ℓ d n : ℕ) [NeZero ℓ] (hd : 0 < d) (hn : 0 < n) : Program ℓ :=
  ⟨fun i => (selectWeight hd hn i).expr,fun i => (selectRate hd hn i).expr⟩

theorem program_basic (ℓ : ℕ) [NeZero ℓ] (hd : 0 < d) (hn : 0 < n) :
    (program ℓ d n hd hn).basicOnly :=
  fun i => ⟨(selectWeight hd hn i).kind,(selectRate hd hn i).kind⟩

theorem program_safe (hd : 0 < d) (hn : 0 < n) (x : Data ℓ) :
    (program ℓ d n hd hn).safe x :=
  fun i => ⟨(selectWeight hd hn i).safe x,(selectRate hd hn i).safe x⟩

theorem program_eval (hd : 0 < d) (hn : 0 < n) (x : Data ℓ) :
    (program ℓ d n hd hn).eval x = select d n x :=
  Prod.ext (funext fun i => (selectWeight hd hn i).value x)
    (funext fun i => (selectRate hd hn i).value x)

theorem program_work (ℓ : ℕ) [NeZero ℓ] (hd : 0 < d) (hn : 0 < n) :
    (program ℓ d n hd hn).work ≤ fitWork ℓ d n := by
  refine le_trans (b := ∑ _ : Fin ℓ, (coordWork ℓ d n + coordWork ℓ d n))
    (sum_le_sum fun i _ => Nat.add_le_add (selectWeight hd hn i).work
      (selectRate hd hn i).work) ?_
  exact le_of_eq (by simp [fitWork]; ring)

/-- Uniform polynomial in the grid parameter, including both vectors,
all eligibility checks, and both branches of each comparison. -/
theorem program_poly (ℓ : ℕ) [NeZero ℓ] (hd : 0 < d) (hn : 0 < n) :
    (program ℓ d n hd hn).work ≤ fitWork ℓ d 1 * n ^ (2 * (2*ℓ-1) + 3) :=
  (program_work ℓ hd hn).trans (fitWork_poly ℓ d n hn)

/-- Specialization to the exact estimator used in the sampling theorem. -/
theorem program_fit (δ R : ℝ) (hn : 0 < n) (z : Fin (2*ℓ) → ℝ) :
    let d := scale δ R
    let P := program ℓ d n (scale_pos δ R) hn
    P.basicOnly ∧ P.safe (δ,R,z) ∧ P.eval (δ,R,z) = fit δ R n z ∧
      P.work ≤ fitWork ℓ d 1 * n ^ (2 * (2*ℓ-1) + 3) :=
  ⟨program_basic _ _ _,program_safe _ _ _,program_eval _ _ _,program_poly _ _ _⟩

/-- The dyadic grid replacement changes only the size input to the generator. -/
theorem dyadic_fit (δ R : ℝ) (hn : 0 < n) (z : Fin (2*ℓ) → ℝ) :
    let d := scale δ R
    let P := program ℓ d (UniformFit.mesh n) (scale_pos δ R) (UniformFit.mesh_pos _)
    P.basicOnly ∧ P.safe (δ,R,z) ∧ P.eval (δ,R,z) = UniformFit.fit δ R n z ∧
      P.work ≤ fitWork ℓ d 1 * 2 ^ (2 * (2*ℓ-1) + 3) * n ^ (2 * (2*ℓ-1) + 3) :=
  ⟨program_basic _ _ _,program_safe _ _ _,program_eval _ _ _,
    (program_work _ _ _).trans (UniformFit.fit_work_bound ℓ _ hn)⟩

end GraphClustering.UniformGrid
