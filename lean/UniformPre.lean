module

public import UniformDyadicGraph
public import NetPreprocess
public import GraphSweepCost

/-! Degree registers, shared empirical histogram and dyadic fit. Only the
mesh scale is a design input to the generator. The evaluation reads the
class bounds and the observed graph. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformPre

open Finset Degree NetEval CandidateNet Inference
open UniformDyadic (sumExpr sumExpr_eval sumExpr_ops sumExpr_safe
  natExpr natExpr_eval natExpr_ops natExpr_safe degreeExpr degreeExpr_eval
  degreeExpr_safe degreeExpr_ops degreeCost GraphSlot)
variable {ℓ n : ℕ}

def isDegree (v : Fin n) (k : ℕ) : Expr (Fin n) :=
  .branch (.var v) (natExpr k) (.branch (natExpr k) (.var v) .one .zero) .zero

def frequency (n k : ℕ) : Expr (Fin n) :=
  .div (sumExpr n (fun v => isDegree v k)) (natExpr n)

theorem isDegree_eval (x : Graph n) (v : Fin n) (k : ℕ) :
    (isDegree v k).eval (degreeInput x) = if degree x v = k then 1 else 0 := by
  simp only [isDegree,Expr.eval,degreeInput,natExpr_eval,Nat.cast_le]
  split_ifs <;> first | rfl | omega

theorem frequency_eval (x : Graph n) (k : Fin (2*ℓ)) :
    (frequency n k.val).eval (degreeInput x) = histogram ℓ x k := by
  simp only [frequency,Expr.eval,sumExpr_eval,isDegree_eval,natExpr_eval,histogram,freq]

theorem frequency_safe (hn : 0 < n) (d : Fin n → ℝ) (k : ℕ) :
    (frequency n k).safe d := by
  rw [frequency,Expr.safe,natExpr_eval]
  refine ⟨sumExpr_safe ?_,natExpr_safe _ _,by exact_mod_cast hn⟩
  intro v
  exact ⟨trivial,natExpr_safe _ _,⟨natExpr_safe _ _,trivial,trivial,trivial⟩,trivial⟩

theorem frequency_ops (n : ℕ) (k : Fin (2*ℓ)) :
    (frequency n k.val).ops ≤ freqWork ℓ n := by
  have h (v : Fin n) : (isDegree v k.val).ops ≤ 8*ℓ+13 := by
    simp only [isDegree,Expr.ops,natExpr_ops]
    omega
  have hh := sumExpr_ops h
  rw [Nat.add_assoc (8*ℓ),show (13:ℕ)+1 = 14 by decide] at hh
  rw [frequency,Expr.ops,natExpr_ops,freqWork]
  omega

def prefixCode (ℓ n : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) : Pre ℓ n :=
  let p := UniformGrid.program ℓ d (UniformFit.mesh n) hd (UniformFit.mesh_pos n)
  ⟨fun k => frequency n k.val,p.weight,p.rate⟩

variable [NeZero ℓ]

theorem prefix_correct (F : Classes ℓ) (hn : 0 < n) :
    let a := prefixCode ℓ n (NetFit.scale_pos F.δ F.R)
    a.ops ≤ preCost F*(n+1)^bound ℓ ∧
    ∀ x : Graph n, a.Safe F (degreeInput x) ∧ a.output F (degreeInput x) = fit F x := by
  intro a
  have h := UniformGrid.dyadic_fit (ℓ := ℓ) F.δ F.R hn
  constructor
  · have hh : (∑ i, (a.freq i).ops) ≤ 2*ℓ * freqWork ℓ n := by
      simpa [a,prefixCode] using sum_le_sum (s := univ)
        (fun i _ => frequency_ops (ℓ := ℓ) n i)
    rw [preCost,Nat.add_mul]
    refine add_le_add (hh.trans (freq_le ℓ n)) ((h 0).2.2.2.trans (Nat.mul_le_mul_left _ ?_))
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right
      (by omega) (le_max_left (fitDegree ℓ) _))
  intro x
  have he : a.hist (degreeInput x) = histogram ℓ x := funext (frequency_eval x)
  have ht := h (a.hist (degreeInput x))
  refine ⟨⟨fun i => frequency_safe hn _ i.val,ht.2.1⟩,ht.2.2.1.trans ?_⟩
  rw [he]
  rfl

structure Program (ℓ n : ℕ) where
  degree : Fin n → Expr (GraphSlot n)
  pre : Pre ℓ n

def generate (ℓ n : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) : Program ℓ n :=
  ⟨degreeExpr,prefixCode ℓ n hd⟩

namespace Program
variable (p : Program ℓ n) (F : Classes ℓ) (g : Graph n)

noncomputable def degrees (v : Fin n) := (p.degree v).eval (UniformDyadic.graphInput F.δ F.R g)

def Safe := (∀ v, (p.degree v).safe (UniformDyadic.graphInput F.δ F.R g)) ∧
  p.pre.Safe F (p.degrees F g)

noncomputable def run := p.pre.output F (p.degrees F g)

def work := (∑ v, (p.degree v).ops) +
  ((∑ i, (p.pre.freq i).ops) + ∑ i, ((p.pre.weight i).ops + (p.pre.rate i).ops))

end Program

noncomputable def budget (F : Classes ℓ) (n : ℕ) :=
  n * degreeCost n + preCost F * (n+1)^bound ℓ

theorem correct (F : Classes ℓ) (hn : 0 < n) :
    let p := generate ℓ n (NetFit.scale_pos F.δ F.R)
    p.work ≤ budget F n ∧ ∀ g : Graph n, p.Safe F g ∧ p.run F g = fit F g := by
  intro p
  obtain ⟨hw,h⟩ := prefix_correct F hn
  constructor
  · have hh : (∑ v, (p.degree v).ops) ≤ n * degreeCost n := by
      simpa [p,generate] using sum_le_sum (s := univ)
        (fun v _ => degreeExpr_ops (n := n) v)
    exact Nat.add_le_add hh hw
  intro g
  have he : p.degrees F g = degreeInput g := funext (degreeExpr_eval _ _ g)
  rw [Program.Safe,Program.run,he]
  exact ⟨⟨fun v => degreeExpr_safe _ v,(h g).1⟩,(h g).2⟩

open GraphSweepCost (Poly const rows)

omit [NeZero ℓ] in
theorem budget_poly (F : Classes ℓ) : Poly (fun n _ => budget F n) := by
  have hd : Poly (fun n _ => degreeCost n) :=
    (rows.mul (((rows.mul (const (1+1))).add (const 1)).add (const 1))).add (const 1)
  exact (rows.mul hd).add ((const (preCost F)).mul ((rows.add (const 1)).pow (bound ℓ)))

end GraphClustering.UniformPre
