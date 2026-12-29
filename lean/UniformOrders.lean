module

public import UniformScore
public import UniformOuter
public import UniformExecute
public import Lemma31

/-! Generating all orders of the corrected score, with a shared scale. -/

@[expose] public section
namespace GraphClustering.Uniform.Score
open GraphClustering.Cycle GraphClustering.Cycle.Compute

variable {n p M B : ℕ}

abbrev Code (n p : ℕ) := Expr (Slot (Fin n) (Fin p))

def order (n p k : ℕ) : Code n p :=
  if n*p = 0 then .nat 0
  else .div (outer numExpr denExpr k) (.pow (.var .scale) k)

def generate (n p M : ℕ) := List.ofFn fun i : Fin M => order n p (i.val+1)

noncomputable def inputs (X : ScoreInput n p) :=
  read X.H (fun e : Fin n × Fin p => X.Y e.1 e.2)

theorem order_cert (X : ScoreInput n p) (hB : 10 ≤ B) (hd : 2*(n+p) ≤ B)
    (k : ℕ) (hk : 0 < k) (hle : 2*k+1 ≤ B) :
    Cert (inputs X) (valid B) B 61 (order n p k) (cycle k X.H X.Y) := by
  rw [order]
  split
  next h =>
    have hz : cycleScale (Fin n) (Fin p) = 0 := by
      simp [cycleScale,← Nat.cast_mul,h]
    rw [cycle,hz,zero_pow hk.ne',div_zero]
    exact ((Cert.nat (x := inputs X) (P := valid B) (k := 0) (by omega : 0+1 ≤ B)).congr
      (Nat.cast_zero)).mono hB (by decide)
  next h =>
    have hz : cycleScale (Fin n) (Fin p) ≠ 0 := by
      rw [cycleScale,Fintype.card_fin,Fintype.card_fin,← Nat.cast_mul]
      exact (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero h)).ne'
    let y := fun e : Fin n × Fin p => X.Y e.1 e.2
    have hw := outer_cert X.H X.symmetric y hB (by simpa using hd) numExpr denExpr
      (num_cert X.H y hB) (den_cert X.H y X.symmetric hB) k hle
    have hscale : Cert (inputs X) (valid B) B 60 (.pow (.var .scale) k)
        (cycleScale (Fin n) (Fin p) ^ k) := by
      refine ⟨rfl,True.intro,True.intro,?_⟩
      rw [Expr.cost,Expr.cost]
      have ht := Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 60)
      rw [pow_one] at ht
      omega
    refine (hw.div hscale hB (pow_ne_zero _ hz)).congr ?_
    rw [cycle,W_eq]

end GraphClustering.Uniform.Score
