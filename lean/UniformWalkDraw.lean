module

public import UniformRawStage
public import PathRawLookup

/-! The standalone color-coding guarantee allows an arbitrary accuracy
exponent. At each vertex read a word for the index n^j. The fit and the
probability generator still use n observations. -/

@[expose] public section
namespace GraphClustering.UniformWalk

open Degree GraphSample UniformDyadic
variable {ℓ n d j : ℕ} {δ R : ℝ}

structure Pre (ℓ n j : ℕ) where
  pass : Pass ℓ n
  seed : Uniform.Expr (Fin (Path.Color.width ((n^j)^3)))
  avg : NetEval.Expr (AuxSlot ℓ)
  edge : NetEval.Expr (Fin 5)

def prepare (ℓ n j : ℕ) [NeZero ℓ] (hd : 0 < d) : Pre ℓ n j :=
  ⟨UniformDyadic.generate ℓ n hd, UniformBits.endpointExpr (n^j) id,
    meanExpr ℓ, UniformRaw.center n⟩

noncomputable section

namespace Pre

variable (P : Pre ℓ n j) (δ R : ℝ) (g : Graph n) (z : Path.Raw.Words n j)

def feed := (δ,R,fun i => (P.pass.freq i).eval (graphInput δ R g))
def fit := P.pass.fit.eval (P.feed δ R g)
def q (v : Fin n) := fun i => (P.pass.prob v i).eval (graphInput δ R g)
def u (v : Fin n) := P.seed.eval (fun i => Path.Color.bit (z v i))
def h (v : Fin n) := fun i => (P.pass.pick i).eval (selectInput (P.q δ R g v) (P.u z v))
def prop (v : Fin n) := P.pass.aux.eval (auxInput (P.fit δ R g) (P.h δ R g z v))
def inputs (v w : Fin n) : Fin 5 → ℝ :=
  ![Path.bit (g (v,w)), Path.bit (g (w,v)), P.avg.eval (auxInput (P.fit δ R g) 0),
    P.prop δ R g z v, P.prop δ R g z w]
def matrix : Path.Mat n := Matrix.of fun v w => P.edge.eval (P.inputs δ R g z v w)

def Safe :=
  (∀ i, (P.pass.freq i).safe (graphInput δ R g)) ∧ P.pass.fit.safe (P.feed δ R g) ∧
  P.avg.safe (auxInput (P.fit δ R g) 0) ∧
  ∀ v, P.seed.safe (fun i => Path.Color.bit (z v i)) ∧
    P.pass.aux.safe (auxInput (P.fit δ R g) (P.h δ R g z v)) ∧
    (∀ i, (P.pass.prob v i).safe (graphInput δ R g) ∧
      (P.pass.pick i).safe (selectInput (P.q δ R g v) (P.u z v))) ∧
    ∀ w, P.edge.safe (P.inputs δ R g z v w)

/-- The bound charges the complete ordinary pass even though the longer
word replaces its seed and the endpoint registers are unnecessary. -/
def work :=
  P.pass.work + n * (P.seed.cost + UniformBits.width ((n^j)^3)) +
    P.avg.ops + n * n * P.edge.ops

end Pre

variable [NeZero ℓ]

theorem prepare_correct (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) (hn : 0 < n)
    (g : Graph n) (z : Path.Raw.Words n j) :
    let P := prepare ℓ n j (NetFit.scale_pos δ R)
    let f := UniformFit.fit (ℓ := ℓ) δ R n
    P.Safe δ R g z ∧ P.fit δ R g = f (histogram ℓ g) ∧
    P.matrix δ R g z = Path.centered (Path.Raw.data f g z) := by
  intro P f
  obtain ⟨η,hη⟩ := hbox
  have hg := graph_posterior hδ hR hη g
  have hf : P.feed δ R g = (δ,R,histogram ℓ g) :=
    Prod.ext rfl (Prod.ext rfl (funext fun i => freqExpr_eval _ _ g i.val))
  let ξ := f (histogram ℓ g)
  have hξ : InBox (δ/2) (R+1) ξ := (UniformFit.fit_spec hδ hR n (histogram ℓ g) hη).1
  have he : P.fit δ R g = ξ := by
    rw [Pre.fit,hf]
    exact (UniformGrid.dyadic_fit δ R hn (histogram ℓ g)).2.2.1
  have hq (v : Fin n) : P.q δ R g v = posterior ξ (degree g v) := funext fun i => (hg v i).1
  have hu (v : Fin n) : P.u z v = BitPosterior.point (z v) := seed_point _
  have hh (v : Fin n) : P.h δ R g z v = Path.Color.hot (Path.Raw.drawBits ξ g z v) := by
    funext i
    rw [Pre.h,hq,hu]
    exact selectExpr_eval (fun a => (posterior_pos (half_pos hδ) hξ _ a).le)
      (posterior_sum (half_pos hδ) hξ _) (point_range _) i
  have ha (v : Fin n) : P.prop δ R g z v = ξ.2 (Path.Raw.drawBits ξ g z v) / mean ξ := by
    rw [Pre.prop,he,hh]
    exact auxExpr_eval _ _
  refine ⟨⟨fun _ => freqExpr_safe _ hn _,UniformGrid.program_safe _ _ _,
    sumExpr_safe (fun _ => ⟨trivial,trivial⟩),?_⟩,he,?_⟩
  · intro v
    refine ⟨UniformBits.endpointExpr_safe _ _ _,?_,fun i =>
      ⟨(hg v i).2.1,selectExpr_safe _ _⟩,?_⟩
    · rw [he]
      exact auxExpr_safe (half_pos hδ) hξ _
    intro w
    exact ⟨⟨trivial,trivial⟩,⟨⟨trivial,trivial⟩,trivial⟩,
      natExpr_safe _ _,by rw [natExpr_eval]; positivity⟩
  ext v w
  simp only [Pre.matrix, Matrix.of_apply, Pre.inputs, ha, he]
  rw [show P.edge = UniformRaw.center n from rfl,UniformRaw.center_eval]
  simp only [show P.avg = meanExpr ℓ from rfl,meanExpr_eval]
  rfl

def preBound (ℓ d j n : ℕ) :=
  passBound d ℓ 1 * n^(2*(2*ℓ-1)+15) + n * (7*(n^j)^3+6 + (n^j)^3) +
    (ℓ*4+1) + n*n*(2*n+11)

theorem prepare_bound (ℓ j : ℕ) [NeZero ℓ] (hd : 0 < d) (hn : 0 < n) :
    (prepare ℓ n j hd).work ≤ preBound ℓ d j n :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (pass_poly ℓ hd hn)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (UniformBits.endpointExpr_cost (n^j) id)
      (UniformBits.width_le _)))) (UniformRaw.mean_ops ℓ))
    (Nat.mul_le_mul_left _ (UniformRaw.center_ops n).le)

end
end GraphClustering.UniformWalk
