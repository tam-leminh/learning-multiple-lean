module

public import UniformCycleExpr

/-! Executable generation of the two-row recurrence. A step writes the four temporary rows before reading them in the final row. -/

@[expose] public section
section
namespace GraphClustering.Cycle.Compute

open Finset Matrix GraphClustering.Uniform
namespace FeatureProgram

variable {k B : ℕ}


/-- Each row has one assignment per destination, enumerated by `destinations`. -/
abbrev Row (k : ℕ) (α : Type) := Index k → Expr α

def destinations (k : ℕ) : List (Index k) := Ordered.items (Index k)

theorem destinations_nodup (k : ℕ) : (destinations k).Nodup := Ordered.nodup _

theorem destinations_mem (z : Index k) : z ∈ destinations k := Ordered.mem z

theorem destinations_card (k : ℕ) : (destinations k).length = (k+1)^9 := by
  simp [destinations,Index,Feature]

inductive Plan : ℕ → Type
  | start (a : Row 0 Empty) (b : Row 1 Empty) : Plan 0
  | stage {k : ℕ} (prior : Plan k) (middle : Bool → Bool → Row (k+1) (Index k))
      (out : Row (k+2) (Temp k)) : Plan (k+1)

def generate : (k : ℕ) → Plan k
  | 0 => .start (fun _ => .one) first
  | k+1 => .stage (generate k) (shift k) (next k)

noncomputable def intermediate (middle : Bool → Bool → Row (k+1) (Index k))
    (u : FeatureRow k) (v : FeatureRow (k+1)) : Temp k → ℝ
  | (none,i) => v i
  | (some (a,b),i) => Expr.eval u (middle a b i)

noncomputable def Plan.eval : {k : ℕ} → Plan k → FeatureRow k × FeatureRow (k+1)
  | _, .start a b => (fun z => Expr.eval Empty.elim (a z),fun z => Expr.eval Empty.elim (b z))
  | _, .stage prior middle out =>
    let t := prior.eval
    let x := intermediate middle t.1 t.2
    (t.2, fun z => Expr.eval x (out z))

def Plan.safe : {k : ℕ} → Plan k → Prop
  | _, .start a b => (∀ z, Expr.safe Empty.elim (a z)) ∧ (∀ z, Expr.safe Empty.elim (b z))
  | _, .stage prior middle out => prior.safe ∧
    (∀ u a b z, Expr.safe u (middle a b z)) ∧ (∀ x z, Expr.safe x (out z))

theorem generate_safe (k : ℕ) : (generate k).safe := by
  induction k with
  | zero => exact ⟨fun _ => trivial,safe_first⟩
  | succ k ih => exact ⟨ih,safe_shift,safe_next⟩

theorem generate_eval (k : ℕ) : (generate k).eval = tables k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h (u : FeatureRow k) (v : FeatureRow (k+1)) :
        intermediate (shift k) u v = temp u v := by
      funext z
      rcases z with ⟨_|⟨a,b⟩,i⟩ <;> rfl
    simp only [generate,Plan.eval,ih,h,tables]

theorem generate_weights (k : ℕ) : (generate k).eval.1 = featureWeights k := by
  rw [generate_eval,tables_eq,featureWeights]

theorem generate_ridge (k : ℕ) (x : Feature → ℝ) :
    featureW k x = ∑ z, (generate k).eval.1 z * (node z ⬝ᵥ x)^k := by
  rw [generate_weights,featureWeights_eq]

theorem W_den_program {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix ι ι ℝ) (hH : H.IsSymm) (y : ι × κ → ℝ) (k : ℕ) :
    W y (den κ H k) = ∑ z, ((generate k).eval.1 z * k.factorial) *
      mg (pairCov κ H) (pairQ (noiseMatrix y) (node z)) k :=
  W_den H hH y k (generate k).eval.1 (generate_ridge k)

/-- Charge expression evaluation and one write for every assignment in the row. -/
def rowCost {α : Type} (f : Row k α) :=
  ((destinations k).map fun z => (f z).cost + 1).sum

def Plan.cost : {k : ℕ} → Plan k → ℕ
  | _, .start a b => rowCost a + rowCost b
  | _, .stage prior middle out => prior.cost +
    (rowCost (middle true true) + rowCost (middle true false) +
    rowCost (middle false true) + rowCost (middle false false)) + rowCost out

end FeatureProgram

end GraphClustering.Cycle.Compute
end
