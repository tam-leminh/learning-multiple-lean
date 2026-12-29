module

public import UniformPre
public import UniformRawCache
public import UniformTrialPass

/-! Operational inputs for both estimators. All dependence on the mixture
class goes through these five real registers and one positive integer.
The additional tuning parameters of each search are supplied separately. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDesign

open Inference Degree UniformDyadic GraphSample
variable {ℓ n : ℕ}

structure Constants where
  scale : ℕ
  positive : 0 < scale
  lo : ℝ
  hi : ℝ
  weak : ℝ
  strong : ℝ
  base : ℝ

noncomputable section

/-- These constants are chosen once, before either dimension. -/
def constants (F : Classes ℓ) : Constants :=
  ⟨NetFit.scale F.δ F.R, NetFit.scale_pos F.δ F.R, F.δ, F.R, F.weak, F.strong,
    Real.exp (-1 / (NetFit.scale F.δ F.R : ℝ))⟩

def input (w : Constants) (g : Graph n) : GraphSlot n → ℝ
  | .lower => w.lo
  | .upper => w.hi
  | .base => w.base
  | .edge e => if g e then 1 else 0

theorem input_eq (F : Classes ℓ) (g : Graph n) :
    input (constants F) g = graphInput F.δ F.R g := by
  funext i
  cases i <;> rfl

def fit (w : Constants) (a : UniformPre.Program ℓ n) (g : Graph n) : Param ℓ :=
  let d := fun v => (a.degree v).eval (input w g)
  let z := NetFit.fitInput w.lo w.hi (a.pre.hist d)
  (fun i => (a.pre.weight i).eval z,fun i => (a.pre.rate i).eval z)

def fitSafe (w : Constants) (a : UniformPre.Program ℓ n) (g : Graph n) : Prop :=
  let d := fun v => (a.degree v).eval (input w g)
  let z := NetFit.fitInput w.lo w.hi (a.pre.hist d)
  (∀ v, (a.degree v).safe (input w g)) ∧
    (∀ i, (a.pre.freq i).safe d) ∧ ∀ i, (a.pre.weight i).safe z ∧ (a.pre.rate i).safe z

theorem fit_eq (F : Classes ℓ) (a : UniformPre.Program ℓ n) (g : Graph n) :
    fit (constants F) a g = a.run F g := by
  unfold fit
  rw [input_eq]
  rfl

theorem fitSafe_iff (F : Classes ℓ) (a : UniformPre.Program ℓ n) (g : Graph n) :
    fitSafe (constants F) a g ↔ a.Safe F g := by
  unfold fitSafe
  rw [input_eq]
  rfl

def load (w : Constants) (B : ℝ) (ξ : Param ℓ) : UniformTrial.Action ℓ → ℝ :=
  Sum.elim (fun a => a.eval (UniformTrialCandidate.input ξ)) ![w.weak,w.strong,B]

theorem load_eq (F : Classes ℓ) (B : ℝ) (ξ : Param ℓ) :
    load (constants F) B ξ = UniformTrial.load F B ξ := rfl

end
end GraphClustering.UniformDesign
