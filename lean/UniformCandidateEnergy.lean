module

public import UniformExp

/-! Generate the strength statistic from the fitted law and the current
candidate. The tree recomputes the weights and denominators at every use. -/

@[expose] public section
namespace GraphClustering.UniformCandidate.Energy
open Degree NetEval UniformExp

variable {ℓ n k : ℕ} {x : Sample ℓ}

def avgRate (ℓ : ℕ) : Expr (Slot ℓ) :=
  sumExpr ℓ fun i => .mul (.var (.weight i)) (.var (.rate i))

def ratio (ℓ : ℕ) : Expr (Slot ℓ) :=
  .div (sumExpr ℓ fun i => .mul (.var (.weight i)) (powExpr (.var (.rate i)) 2))
    (avgRate ℓ)

def sizeMass (ℓ n k : ℕ) : Expr (Slot ℓ) :=
  .div (.mul (natExpr k) (massExpr ℓ n 4 k)) (avgRate ℓ)

def average (n k : ℕ) (s : Fin ℓ → Slot ℓ) : Expr (Slot ℓ) :=
  sumExpr ℓ fun i => .mul (posteriorExpr n 4 k i) (.var (s i))

def moment (n : ℕ) (w : ℕ → Expr (Slot ℓ)) (s : Fin ℓ → Slot ℓ) : Expr (Slot ℓ) :=
  sumExpr n fun k => .mul (w k.val) (powExpr (average n k.val s) 2)

def interactionSq (ℓ : ℕ) : Expr (Slot ℓ) := powExpr (.var .interaction) 2

def generate (ℓ n : ℕ) : Expr (Slot ℓ) :=
  .add (moment n (massExpr ℓ n 4) Slot.q)
    (.div (.mul (.mul (avgRate ℓ) (interactionSq ℓ))
      (powExpr (moment n (sizeMass ℓ n) Slot.r) 2))
      (.sub .one (.mul (ratio ℓ) (interactionSq ℓ))))

theorem avgRate_eval (x : Sample ℓ) : (avgRate ℓ).eval (input x) = mean x.1 := by
  rw [avgRate,eval_sumExpr]
  rfl

theorem ratio_eval (x : Sample ℓ) : (ratio ℓ).eval (input x) = cg x.1 := by
  simp only [ratio,Expr.eval,eval_sumExpr,eval_powExpr,avgRate_eval,input,cg]

theorem sizeMass_eval (x : Sample ℓ) (n k : ℕ) :
    (sizeMass ℓ n k).eval (input x) = approxSizeMass n 4 x.1 k := by
  simp only [sizeMass,Expr.eval,eval_natExpr,eval_massExpr,avgRate_eval,approxSizeMass]

theorem average_eval (x : Sample ℓ) (n k : ℕ) (s : Fin ℓ → Slot ℓ) :
    (average n k s).eval (input x) = approxAvg n 4 x.1 (fun i => input x (s i)) k := by
  simp only [average,eval_sumExpr,Expr.eval,eval_posteriorExpr,approxAvg]

theorem generate_eval (x : Sample ℓ) (n : ℕ) :
    (generate ℓ n).eval (input x) = approx n x.1 x.2 := by
  simp only [generate,moment,interactionSq,Expr.eval,eval_sumExpr,eval_powExpr,avgRate_eval,
    ratio_eval,eval_massExpr,sizeMass_eval,average_eval,approx,energy,vertex,endpoint,
    ← Fin.sum_univ_eq_sum_range,input]

theorem avgRate_safe (x : Sample ℓ) : (avgRate ℓ).safe (input x) :=
  safe_sumExpr fun _ => ⟨trivial,trivial⟩

variable [NeZero ℓ]

theorem ratio_safe (hx : Ready n 4 x) : (ratio ℓ).safe (input x) :=
  ⟨safe_sumExpr (fun _ => ⟨trivial,by apply safe_powExpr; trivial⟩),avgRate_safe x,
    hx.mean_pos.trans_eq (avgRate_eval x).symm⟩

theorem sizeMass_safe (hx : Ready n 4 x) (k : ℕ) :
    (sizeMass ℓ n k).safe (input x) :=
  ⟨⟨safe_natExpr _ _,safe_massExpr hx.1 _ _ _⟩,avgRate_safe x,
    hx.mean_pos.trans_eq (avgRate_eval x).symm⟩

theorem moment_safe (hx : Ready n 4 x) {w : ℕ → Expr (Slot ℓ)}
    (hw : ∀ k, (w k).safe (input x)) (s : Fin ℓ → Slot ℓ) :
    (moment n w s).safe (input x) :=
  by
  unfold moment
  apply safe_sumExpr
  intro k
  refine ⟨hw k.val,?_⟩
  apply safe_powExpr
  unfold average
  exact safe_sumExpr fun i => ⟨safe_posteriorExpr hx k.val i,trivial⟩

theorem generate_safe (hx : EnergyReady n 4 x) : (generate ℓ n).safe (input x) := by
  have ht : (interactionSq ℓ).safe (input x) := by
    unfold interactionSq
    apply safe_powExpr
    trivial
  refine ⟨moment_safe hx.1 (safe_massExpr hx.1.1 _ _) _,
    ⟨⟨avgRate_safe x,ht⟩,safe_powExpr (moment_safe hx.1 (sizeMass_safe hx.1) _) _⟩,
    ⟨trivial,ratio_safe hx.1,ht⟩,?_⟩
  simp only [Expr.eval,ratio_eval,interactionSq,eval_powExpr,input]
  exact hx.2

end GraphClustering.UniformCandidate.Energy
