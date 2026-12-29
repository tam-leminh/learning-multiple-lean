module

public import UniformThresholdScale
public import UniformHorizon

/-! Integer loop limits and the decision threshold for the probe statistic.
A bounded descending scan computes each floor. A width larger than n gives
no complete block when the number of steps is at most n, so it is enough
to return n+1 in that case. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Uniform.Threshold

open GraphClustering.NetEval GraphClustering.TrialSearch
open GraphClustering.UniformDyadic (natExpr natExpr_eval natExpr_ops natExpr_safe
  power_eval power_ops power_safe)

inductive Slot where
  | scale
  | fraction
  | signal
  | width

def feed (x : Input → ℝ) (r w : ℝ) : Slot → ℝ
  | .scale => r
  | .fraction => x .fraction
  | .signal => x .signal
  | .width => w

def stepExpr (n : ℕ) : Expr Slot :=
  .mul (.mul (.var .fraction) (natExpr n)) (UniformDyadic.power (.var .scale) 2)

def widthExpr : Expr Slot :=
  .div .one (.mul (natExpr 10) (.var .scale))

def trigger : Expr Slot :=
  .div (.mul (.mul (.var .width) (UniformDyadic.power (.var .signal) 2))
    (UniformDyadic.power (.var .scale) 2)) (natExpr 10)

def floorExpr (k : ℕ) : Expr Unit := Horizon.scan (.var ()) k

noncomputable def floorIndex (s : ℝ) (k : ℕ) : ℕ :=
  Horizon.chooseIndex (fun j => decide ((natExpr j).eval (fun _ : Unit => s) ≤ s)) k

theorem floor_index (s : ℝ) (k : ℕ) :
    (floorExpr k).eval (fun _ => s) = (floorIndex s k : ℝ) :=
  Horizon.scan_index (.var ()) (fun _ => s) k

theorem floor_eq (s : ℝ) (k : ℕ) : floorIndex s k = min k ⌊s⌋₊ := by
  apply Nat.cast_injective (R := ℝ)
  exact (floor_index s k).symm.trans (Horizon.scan_eval (.var ()) (fun _ => s) k)

theorem floor_safe (s : ℝ) (k : ℕ) : (floorExpr k).safe (fun _ => s) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨natExpr_safe _ _,trivial,natExpr_safe _ _,ih⟩

theorem floor_ops (k : ℕ) : (floorExpr k).ops = 2*k^2+6*k+1 := by
  rw [floorExpr,Horizon.scan_ops,Expr.ops]
  omega

structure Program (n : ℕ) where
  radius : Expr Input
  steps : Expr Slot
  width : Expr Slot
  limit : Expr Slot

def generate (n : ℕ) : Program n :=
  ⟨scale n,stepExpr n,widthExpr,trigger⟩

structure Result where
  r : ℝ
  u : ℕ
  w : ℕ
  threshold : ℝ

namespace Program

variable {n : ℕ} (p : Program n) (x : Input → ℝ)

noncomputable def run : Result :=
  let r := p.radius.eval x
  let a := feed x r 0
  let v := p.steps.eval a
  let z := p.width.eval a
  let w := (floorExpr (n+1)).eval (fun _ => z)
  ⟨r, floorIndex v n, floorIndex z (n+1), p.limit.eval (feed x r w)⟩

def Safe : Prop :=
  let r := p.radius.eval x
  let a := feed x r 0
  let v := p.steps.eval a
  let z := p.width.eval a
  let w := (floorExpr (n+1)).eval (fun _ => z)
  p.radius.safe x ∧ p.steps.safe a ∧ p.width.safe a ∧
    (floorExpr n).safe (fun _ => v) ∧ (floorExpr (n+1)).safe (fun _ => z) ∧
    p.limit.safe (feed x r w)

/-- Charge both the integer and the real copy of the width, even though
they use the same comparisons. All candidate integers are built from one. -/
def work : ℕ :=
  p.radius.ops + p.steps.ops + p.width.ops + (floorExpr n).ops +
    2 * (floorExpr (n+1)).ops + p.limit.ops

end Program

noncomputable def output (t : Params) (c₂ : ℝ) (n : ℕ) : Result :=
  (generate n).run (design t c₂)

theorem r_eq (t : Params) (c₂ : ℝ) (n : ℕ) :
    (output t c₂ n).r = dyadic c₂ n := scale_eval t c₂ n

theorem u_eq (t : Params) (c₂ : ℝ) (n : ℕ) :
    (output t c₂ n).u = min n (steps t n (dyadic c₂ n)) := by
  simp only [output,generate,Program.run,stepExpr,floor_eq,Expr.eval,power_eval,
    natExpr_eval,feed,scale_eval,design,steps]

theorem w_eq (t : Params) (c₂ : ℝ) (n : ℕ) :
    (output t c₂ n).w = min (n+1) (width (dyadic c₂ n)) := by
  simp only [output,generate,Program.run,widthExpr,floor_eq,Expr.eval,
    natExpr_eval,Nat.cast_ofNat,feed,scale_eval,width]

theorem threshold_eq (t : Params) (c₂ : ℝ) (n : ℕ) :
    (output t c₂ n).threshold =
      (min (n+1) (width (dyadic c₂ n)) : ℕ) * t.b^2 * (dyadic c₂ n)^2 / 10 := by
  simp only [output,generate,Program.run,widthExpr,trigger,Expr.eval,power_eval,
    natExpr_eval,Nat.cast_ofNat,feed,scale_eval,design,floor_index,floor_eq,width]

theorem safe (t : Params) (c₂ : ℝ) (n : ℕ) :
    (generate n).Safe (design t c₂) := by
  have hp : 0 < (scale n).eval (design t c₂) := by rw [scale_eval]; exact dyadic_pos _ _
  have ht (x : Slot → ℝ) (i : Slot) : (UniformDyadic.power (.var i) 2).safe x :=
    power_safe (x := x) (t := .var i) trivial _
  have hs (x : Slot → ℝ) : (stepExpr n).safe x :=
    ⟨⟨trivial,natExpr_safe _ _⟩,ht _ _⟩
  have hw (x : Slot → ℝ) (hx : 0 < x .scale) : widthExpr.safe x :=
    ⟨trivial,⟨natExpr_safe _ _,trivial⟩,by rw [Expr.eval,natExpr_eval,Expr.eval]; positivity⟩
  have hc (x : Slot → ℝ) : trigger.safe x :=
    ⟨⟨⟨trivial,ht _ _⟩,ht _ _⟩,natExpr_safe _ _,by rw [natExpr_eval]; norm_num⟩
  exact ⟨scale_safe _ _,hs _,hw _ hp,floor_safe _ _,floor_safe _ _,hc _⟩

theorem work_quadratic (n : ℕ) : (generate n).work ≤ 256*(n+1)^2 := by
  simp only [generate,Program.work,stepExpr,widthExpr,trigger,Expr.ops,power_ops,
    natExpr_ops,floor_ops]
  nlinarith only [scale_ops n, Nat.zero_le n, Nat.zero_le (n^2)]

theorem work_le (n : ℕ) : (generate n).work ≤ 4096*(n+1)^4 :=
  (work_quadratic n).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide)))

end GraphClustering.Uniform.Threshold
