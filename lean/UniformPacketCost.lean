module

public import UniformPacketProgram
public import GraphSweepCost
public import UniformCandidateSize

/-! The arithmetic count pays for the two offsets at every candidate. It
includes both branches even when a failed normalization ends a call early. -/

@[expose] public section
namespace GraphClustering.UniformPacket

open GraphClustering.Cycle NetEval UniformDyadic CandidateNet Inference
open GraphSweepCost (Poly rows cols const)

variable {m n p j ℓ : ℕ}

def cap (m n p : ℕ) :=
  m * (4 + n*n + n*p + n + (2*(n+p+n)+10)^139 + weightCost n) +
  (m*2+1) + (2*m+1+weightCost n+1) + (20*(n+1)+1) + 4

theorem packet_bound (m p : ℕ) (h : 4^j ≤ n) :
    (generate m n p j).work ≤ cap m n p := by
  have hj : j ≤ n :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j)).trans h
  have hw : weightCost (4^j) ≤ weightCost n := by unfold weightCost; gcongr
  have h₁ : Uniform.Score.operations (Uniform.Score.generate n p (4^j)) ≤
      (2*(n+p+n)+10)^139 := (Uniform.Score.lemma31 n p (4^j)).1.trans (by gcongr)
  have h₂ := (weights_ops (4^j)).trans hw
  have h₃ : (sumExpr m Expr.var).ops ≤ m*2+1 :=
    sumExpr_ops (a := 1) fun _ => le_rfl
  have h₄ : (clock m (4^j)).ops ≤ 2*m+1+weightCost n+1 :=
    (clock_ops _ _).trans (by gcongr)
  have h₅ : (penalty j).ops ≤ 20*(n+1)+1 := (penalty_ops j).trans (by gcongr)
  dsimp only [Program.work,generate,cap]
  gcongr

noncomputable def budget (_F : Classes ℓ) (m n p q : ℕ) :=
  8 + UniformCandidate.budget ℓ n * (cap m n p + m*q + 24)

theorem cap_poly (m : ℕ) : Poly (cap m) := by
  have hw : Poly (fun n _ => weightCost n) :=
    (rows.mul (((const 2).mul rows).add (const 10))).add (const 1)
  have hu : Poly (fun n p => (2*(n+p+n)+10)^139) :=
    (((const 2).mul ((rows.add cols).add rows)).add (const 10)).pow 139
  have hs := (((((const 4).add (rows.mul rows)).add (rows.mul cols)).add rows).add hu).add hw
  have ht := ((const (2*m+1)).add hw).add (const 1)
  have hj := ((const 20).mul (rows.add (const 1))).add (const 1)
  exact (((((const m).mul hs).add (const (m*2+1))).add ht).add hj).add (const 4)

theorem budget_poly (F : Classes ℓ) (m : ℕ) {q : ℕ → ℕ}
    (hq : Poly (fun n _ => q n)) :
    Poly (fun n p => budget F m n p (q n)) := by
  have h := UniformCandidate.polynomial ℓ
  exact (const 8).add (h.mul (((cap_poly m).add ((const m).mul hq)).add (const 24)))

end GraphClustering.UniformPacket
