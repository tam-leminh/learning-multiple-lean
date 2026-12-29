module

public import CycleDiag

/-! Finite uniform bounds used for the diagram estimates. -/

@[expose] public section
open Matrix Finset
namespace GraphClustering.Cycle.Diag
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

structure Bounds (M : ℕ) (C L : ℝ) (A : Coordinate ι κ) : Prop where
  tr2 : (A.H ^ 2).trace = Fintype.card ι
  tr4 : (A.H ^ 4).trace ≤ C * Fintype.card ι
  nu : A.ν ≤ C
  x : Real.sqrt (A.X ⬝ᵥ A.X) ≤ C
  u : Real.sqrt (A.U ⬝ᵥ A.U) ≤ C
  hx : Real.sqrt ((A.H *ᵥ A.X) ⬝ᵥ (A.H *ᵥ A.X)) ≤ C * L
  level : (max 1 |A.level|)^M ≤ C
  coef : ∀ k ∈ Icc 3 M, |A.c k| ≤ C

structure Aspect (ι κ : Type*) [Fintype ι] [Fintype κ] (C : ℝ) : Prop where
  lower : (Fintype.card ι : ℝ) ≤ C * Fintype.card κ
  upper : (Fintype.card κ : ℝ) ≤ C * Fintype.card ι

end
end GraphClustering.Cycle.Diag
