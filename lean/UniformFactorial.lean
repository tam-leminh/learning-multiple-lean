module

public import UniformCert

@[expose] public section
namespace GraphClustering.Uniform
variable {I : Type} {x : I → ℝ} {P : I → Prop} {B n : ℕ}

def factorial {I : Type} : ℕ → Expr I
  | 0 => .one
  | k+1 => .mul (.nat (k+1)) (factorial k)

theorem factorial_spec (x : I → ℝ) (P : I → Prop) (n : ℕ) :
    Expr.eval x (factorial n) = n.factorial ∧ Expr.safe x (factorial n) ∧
    Uses P (factorial n) ∧ (factorial (I := I) n).cost ≤ (n+2)^2 := by
  induction n with
  | zero => simp [factorial,Expr.eval,Expr.safe,Uses,Expr.cost]
  | succ k ih =>
    rw [factorial,Expr.eval,Expr.eval,ih.1,Nat.factorial_succ,Nat.cast_mul]
    refine ⟨rfl,⟨True.intro,ih.2.1⟩,⟨True.intro,ih.2.2.1⟩,?_⟩
    rw [Expr.cost,Expr.cost]
    nlinarith [ih.2.2.2]

theorem factorial_cert (hB : 10 ≤ B) (hn : n+1 ≤ B) :
    Cert x P B 4 (factorial n) n.factorial := by
  obtain ⟨he,hs,hu,hc⟩ := factorial_spec x P n
  refine ⟨he,hs,hu,hc.trans ?_⟩
  rw [show 4 = 2*2 by decide, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

end GraphClustering.Uniform
