module

public import TrialGrid
public import UniformDyadicBase
public import ShortSearchOutput

/-! Arithmetic eligibility test and report for a single trial.
The fixed-size program reads the fit, raw coordinates and candidate. -/

@[expose] public section
namespace GraphClustering.UniformTrial
open Degree CandidateNet NetEval UniformDyadic Inference
variable {ℓ n : ℕ}

inductive Input (ℓ : ℕ) where
  | weight (i : Fin ℓ)
  | rate (i : Fin ℓ)
  | rawQ (i : Fin ℓ)
  | rawR (i : Fin ℓ)
  | q (i : Fin ℓ)
  | r (i : Fin ℓ)
  | t
  | weak
  | strong
  | bound
  deriving Fintype

abbrev E (ℓ : ℕ) := Expr (Input ℓ)

noncomputable def read (ξ : Param ℓ) (u e : Triple ℓ) (w s B : ℝ) : Input ℓ → ℝ
  | .weight i => ξ.1 i
  | .rate i => ξ.2 i
  | .rawQ i => u.1 i
  | .rawR i => u.2.1 i
  | .q i => e.1 i
  | .r i => e.2.1 i
  | .t => e.2.2
  | .weak => w
  | .strong => s
  | .bound => B

def avg (ℓ : ℕ) : E ℓ :=
  sumExpr ℓ fun i => .mul (.var (.weight i)) (.var (.rate i))

def branching (ℓ : ℕ) : E ℓ :=
  .div (sumExpr ℓ fun i => .mul (.var (.weight i))
    (.mul (.var (.rate i)) (.var (.rate i)))) (avg ℓ)

def cov (ℓ : ℕ) : E ℓ :=
  .sub (.div (sumExpr ℓ fun i =>
    .mul (.mul (.var (.weight i)) (.var (.rate i))) (.var (.q i))) (avg ℓ)) .one

def clipExpr (a : E ℓ) : E ℓ :=
  let b := Expr.branch .one a .one a
  let m : E ℓ := .sub .zero .one
  .branch m b b m

def absExpr (a : E ℓ) : E ℓ :=
  .branch .zero a a (.sub .zero a)

def globalTests (ℓ : ℕ) : List (E ℓ × E ℓ) :=
  let t : E ℓ := .var .t
  let mass : E ℓ := sumExpr ℓ fun i => .mul (.var (.weight i)) (.var (.q i))
  [(.div .one (natExpr 2), sumExpr ℓ fun i => .mul (.var (.weight i)) (.var (.rawQ i))),
   (mass,.one), (.one,mass),
   (.div .one (natExpr 8), sumExpr ℓ fun i => .mul (.var (.weight i)) (.var (.r i))),
   (absExpr t,.var .strong), (.mul (branching ℓ) (.mul t t),.var .bound),
   (.div (.var .weak) (natExpr 2),absExpr t)]

def localTests (i : Fin ℓ) : List (E ℓ × E ℓ) :=
  let q := Expr.var (Input.q i)
  let r := Expr.var (Input.r i)
  [(.var (.rawR i),.sqrt (natExpr 2)), (.zero,q), (q,natExpr 4),
   (.zero,r), (r,natExpr 2), (.mul r r,q)]

def tests (ℓ : ℕ) := globalTests ℓ ++ (List.finRange ℓ).flatMap localTests

def passes (x : Input ℓ → ℝ) (l : List (E ℓ × E ℓ)) : Prop :=
  ∀ a ∈ l, a.1.eval x ≤ a.2.eval x

def safeTests (x : Input ℓ → ℝ) (l : List (E ℓ × E ℓ)) : Prop :=
  ∀ a ∈ l, a.1.safe x ∧ a.2.safe x

def testWork (ℓ : ℕ) :=
  ((tests ℓ).map fun a => a.1.ops + a.2.ops + 1).sum + (clipExpr (cov ℓ)).ops

variable {ξ : Param ℓ} {u e : Triple ℓ} {w s B : ℝ}

theorem avg_eq : (avg ℓ).eval (read ξ u e w s B) = mean ξ := by
  rw [avg,sumExpr_eval]
  rfl

theorem abs_eq (x : Input ℓ → ℝ) (a : E ℓ) : (absExpr a).eval x = |a.eval x| := by
  simp only [absExpr,Expr.eval,zero_sub,abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem clip_eq (x : Input ℓ → ℝ) (a : E ℓ) :
    (clipExpr a).eval x = ShortSearch.clip (a.eval x) := by
  simp only [clipExpr,Expr.eval,ShortSearch.clip,min_def,max_def,zero_sub]
  rfl

theorem report_eq :
    (clipExpr (cov ℓ)).eval (read ξ u e w s B) =
      ShortSearch.clip (Degree.covariance ξ e) := by
  simp only [clip_eq,cov,Expr.eval,avg_eq,sumExpr_eval,read,Degree.covariance]

theorem test_iff :
    passes (read ξ u e w s B) (tests ℓ) ↔
      1/2 ≤ massQ ξ u ∧ (∀ i, u.2.1 i ≤ Real.sqrt 2) ∧ Valid ξ (w/2) s B e := by
  have h (x : Input ℓ → ℝ) :
      passes x (tests ℓ) ↔ passes x (globalTests ℓ) ∧ ∀ i, passes x (localTests i) := by
    simp [passes,tests,List.mem_flatMap,or_imp,forall_and]
    grind
  rw [h]
  simp only [passes,globalTests,localTests,List.forall_mem_cons,List.not_mem_nil,
    false_implies,forall_true_iff,and_true,abs_eq,branching,Expr.eval,avg_eq,
    sumExpr_eval,read,natExpr_eval,Nat.cast_ofNat,← sq,massQ]
  constructor
  · rintro ⟨⟨a,b,c,d,f,g,h⟩,j⟩
    exact ⟨a,fun i => (j i).1,⟨⟨fun i => (j i).2.1,fun i => (j i).2.2.1,
      fun i => (j i).2.2.2.1,fun i => (j i).2.2.2.2.1,fun i => (j i).2.2.2.2.2,
      le_antisymm b c,d,f,g⟩,h⟩⟩
  · rintro ⟨a,b,h⟩
    exact ⟨⟨a,h.total.le,h.total.ge,h.avg_min,h.abs_le,h.subcritical,h.low⟩,
      fun i => ⟨b i,h.q_nonneg i,h.q_le i,h.r_nonneg i,h.r_le i,h.r_sq_le i⟩⟩

theorem keep_iff [NeZero ℓ] (F : Classes ℓ) (j : CandidateNet.Index ℓ n) :
    passes (read ξ (TrialSearch.raw j) (TrialSearch.candidate ξ j) F.weak F.strong B)
      (tests ℓ) ↔ TrialSearch.keep F B ξ j := test_iff


theorem safe [NeZero ℓ] {δ R : ℝ} (hδ : 0 < δ) (hξ : InBox δ R ξ) :
    safeTests (read ξ u e w s B) (tests ℓ) ∧
      (clipExpr (cov ℓ)).safe (read ξ u e w s B) := by
  let x := read ξ u e w s B
  have ha : (avg ℓ).safe x := sumExpr_safe (fun _ => ⟨trivial,trivial⟩)
  have hb : (branching ℓ).safe x := by
    rw [branching,Expr.safe]
    exact ⟨sumExpr_safe (fun _ => ⟨trivial,trivial,trivial⟩),ha,
      (mean_pos hδ hξ).trans_eq avg_eq.symm⟩
  have hc : (cov ℓ).safe x := by
    exact ⟨⟨sumExpr_safe (fun _ => ⟨⟨trivial,trivial⟩,trivial⟩),ha,
      (mean_pos hδ hξ).trans_eq avg_eq.symm⟩,trivial⟩
  have hd (f : Fin ℓ → Input ℓ) :
      (sumExpr ℓ (fun i => .mul (.var (Input.weight i)) (.var (f i)))).safe x :=
    sumExpr_safe (fun _ => ⟨trivial,trivial⟩)
  change safeTests x _ ∧ (clipExpr (cov ℓ)).safe x
  constructor
  · simp [safeTests,tests,globalTests,localTests,absExpr,Expr.safe,
      natExpr_eval,natExpr_safe,hb,hd]
    intro a b i h
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp [Expr.safe,natExpr_eval,natExpr_safe]
  · simp [clipExpr,Expr.safe,hc]

end GraphClustering.UniformTrial
