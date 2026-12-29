module

public import UniformDyadicLookup
public import DegreeMass

/-! Exact posterior coordinates on the dyadic grid. Each expression has
the same one fixed real literal, read through the base slot. Its other
inputs are the fitted weights and rates. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDyadic

open NetEval
variable {d n k ℓ : ℕ} {δ R : ℝ} {η : Degree.Param ℓ}

inductive Slot (ℓ : ℕ) where
  | base
  | weight (i : Fin ℓ)
  | rate (i : Fin ℓ)
  deriving DecidableEq

noncomputable def input (d : ℕ) (η : Degree.Param ℓ) : Slot ℓ → ℝ
  | .base => Real.exp (-1 / (d : ℝ))
  | .weight i => η.1 i
  | .rate i => η.2 i

def weight (d n k : ℕ) (i : Fin ℓ) : Expr (Slot ℓ) :=
  .mul (.var (.weight i)) (.div (.mul (rateExp d n (.var .base) (.var (.rate i)))
    (power (.var (.rate i)) k)) (fac k))

def mass (d ℓ n k : ℕ) : Expr (Slot ℓ) := sumExpr ℓ (weight d n k)

def posterior (d ℓ n k : ℕ) (i : Fin ℓ) : Expr (Slot ℓ) :=
  .div (weight d n k i) (mass d ℓ n k)

theorem weight_eval (hg : ∀ i, onGrid d n (η.2 i)) (k : ℕ) (i : Fin ℓ) :
    (weight d n k i).eval (input d η) = η.1 i * Degree.phi (η.2 i) k := by
  have ha : (Expr.var .base).eval (input d η) = Real.exp (-1 / (d : ℝ)) := rfl
  have hi : onGrid d n ((Expr.var (.rate i)).eval (input d η)) := hg i
  rw [weight, Expr.eval, Expr.eval, Expr.eval, Expr.eval, rateExp_eval ha hi, power_eval, fac_eval]
  rfl

theorem mass_eval (hg : ∀ i, onGrid d n (η.2 i)) (k : ℕ) :
    (mass d ℓ n k).eval (input d η) = Degree.mass η k := by
  simp only [mass, sumExpr_eval, weight_eval hg, Degree.mass]

theorem posterior_eval (hg : ∀ i, onGrid d n (η.2 i)) (k : ℕ) (i : Fin ℓ) :
    (posterior d ℓ n k i).eval (input d η) = Degree.posterior η k i := by
  rw [posterior, Expr.eval, weight_eval hg, mass_eval hg, Degree.posterior]

theorem weight_safe (d n k : ℕ) (η : Degree.Param ℓ) (i : Fin ℓ) :
    (weight d n k i).safe (input d η) := by
  have ha : (Expr.var .base).eval (input d η) = Real.exp (-1 / (d : ℝ)) := rfl
  have hi : (Expr.var (.rate i)).safe (input d η) := trivial
  refine ⟨trivial, ⟨rateExp_safe ha trivial hi d n, power_safe hi k⟩,
    fac_safe _ _, ?_⟩
  rw [fac_eval]
  exact_mod_cast Nat.factorial_pos k

theorem mass_safe (d n k : ℕ) (η : Degree.Param ℓ) :
    (mass d ℓ n k).safe (input d η) :=
  sumExpr_safe (weight_safe d n k η)

theorem posterior_safe [NeZero ℓ] (hδ : 0 < δ) (hη : Degree.InBox δ R η)
    (hg : ∀ i, onGrid d n (η.2 i)) (k : ℕ) (i : Fin ℓ) :
    (posterior d ℓ n k i).safe (input d η) := by
  refine ⟨weight_safe d n k η i, mass_safe d n k η, ?_⟩
  rw [mass_eval hg]
  exact Degree.mass_pos hδ hη k

def weightCost (d n k : ℕ) := rateCost d n + k * (k+5) + 6

def posteriorCost (d ℓ n k : ℕ) := (ℓ+1) * (weightCost d n k + 1) + 1

theorem weight_ops (d n k : ℕ) (i : Fin ℓ) :
    (weight d n k i).ops ≤ weightCost d n k := by
  rw [weight, Expr.ops, Expr.ops, Expr.ops, Expr.ops, power_ops, Expr.ops, fac_ops]
  have h := rateExp_ops d n (.base : Slot ℓ) (.rate i)
  rw [weightCost, Nat.mul_add k k 5, Nat.mul_add k k 3]
  omega

theorem mass_ops (d ℓ n k : ℕ) :
    (mass d ℓ n k).ops ≤ ℓ * (weightCost d n k + 1) + 1 :=
  sumExpr_ops (weight_ops d n k)

theorem posterior_ops (d n k : ℕ) (i : Fin ℓ) :
    (posterior d ℓ n k i).ops ≤ posteriorCost d ℓ n k := by
  rw [posterior, Expr.ops, posteriorCost, Nat.succ_mul]
  have := mass_ops d ℓ n k
  have := weight_ops d n k i
  omega

def coefficient (d ℓ : ℕ) :=
  let B := (d+1) * d * 3
  (ℓ+1) * (B * (B * 7 + 6) + 14) + 1

theorem posteriorCost_le (d ℓ : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    posteriorCost d ℓ n k ≤ coefficient d ℓ * n^3 := by
  let B := (d+1) * d * 3
  let b := (d+1) * d * (2*n+1)
  have h₁ : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
  have h₂ : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have hb : b ≤ B * n := by
    unfold b B
    rw [Nat.mul_assoc _ 3 n]
    exact Nat.mul_le_mul_left _ (by omega)
  have hbr : branchCost n b ≤ (B*7+6) * n^2 := by
    calc
      _ = b * (n+6) + 6 := by unfold branchCost; ring
      _ ≤ B * n * (7*n) + 6 * n^2 :=
        Nat.add_le_add (Nat.mul_le_mul hb (by omega)) (by omega)
      _ = _ := by ring
  have hw : weightCost d n k + 1 ≤ (B*(B*7+6)+14) * n^3 := by
    have hr := Nat.mul_le_mul hb hbr
    have ht : k * (k+5) ≤ n * (6*n) := Nat.mul_le_mul hk (by omega)
    calc
      _ = b * branchCost n b + k * (k+5) + 8 := by
        unfold weightCost rateCost b
        dsimp only
        ring
      _ ≤ B*n * ((B*7+6)*n^2) + 6 * n^3 + 8 * n^3 := by
        rw [show n * (6*n) = 6 * n^2 by ring] at ht
        omega
      _ = _ := by ring
  calc
    _ ≤ (ℓ+1) * ((B*(B*7+6)+14) * n^3) + n^3 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hw) (h₁.trans h₂)
    _ = _ := by unfold coefficient B; ring

/-- Uniform cubic size per posterior entry, for every graph degree. -/
theorem posterior_cubic (d : ℕ) (hn : 0 < n) (hk : k ≤ n) (i : Fin ℓ) :
    (posterior d ℓ n k i).ops ≤ coefficient d ℓ * n^3 :=
  (posterior_ops d n k i).trans (posteriorCost_le d ℓ hn hk)

end GraphClustering.UniformDyadic
