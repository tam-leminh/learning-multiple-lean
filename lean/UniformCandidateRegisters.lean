module

public import UniformTrialPass
public import NetWorkChecks

/-! Use the trial-coordinate arithmetic for each grid point. The moment
bound on the raw second block is specific to Theorem 5, so its test here
reads zero. The normalized second block retains every actual coordinate. -/

@[expose] public section
namespace GraphClustering.UniformCandidate

open Degree CandidateNet Inference Cube NetEval
open CandidateNet.Work (Args point raw pass)
open UniformTrial (Action Input prepare load read)

variable {ℓ n : ℕ} {δ R B : ℝ} {ξ : Param ℓ} {u e : Triple ℓ}
  {F : Classes ℓ} {g : Given} {x : Args ℓ}

abbrev Row (ℓ : ℕ) := Input ℓ → Action ℓ

def moment (ℓ : ℕ) : Expr (Input ℓ) :=
  UniformDyadic.sumExpr ℓ fun j => .mul (.var (.weight j)) (.var (.r j))

def slot : Slot ℓ → Input ℓ
  | .weight j => .weight j
  | .rate j => .rate j
  | .q j => .q j
  | .r j => .r j
  | .interaction => .t

noncomputable section

def registers (F : Classes ℓ) (B : ℝ) (g : Given) (x : Args ℓ) (row : Row ℓ) :
    Input ℓ → ℝ
  | .rawR _ => 0
  | .t => if g 0 then x.info.interaction else load F B x.fit (row .t)
  | a => load F B x.fit (row a)

def rawBlock (g : Given) (i : Index ℓ n) (x : Args ℓ) : Triple ℓ :=
  ((raw g i x).1,0,0)

def packet (v : Input ℓ → ℝ) : Triple ℓ × ℝ :=
  ((fun j => v (.q j),fun j => v (.r j),v .t),(UniformTrial.cov ℓ).eval v)

variable {w s : ℝ}

theorem read_packet : packet (read ξ u e w s B) = (e,Degree.covariance ξ e) := by
  simp only [packet,UniformTrial.cov,Expr.eval,UniformTrial.avg_eq,UniformDyadic.sumExpr_eval,
    UniformTrial.read,Degree.covariance]

theorem read_slot : read ξ u e w s B ∘ slot = NetEval.input (ξ,e) := by
  funext a
  cases a <;> rfl

theorem read_moment : (moment ℓ).eval (read ξ u e w s B) = root ξ e := by
  rw [moment,UniformDyadic.sumExpr_eval]
  rfl

theorem moment_safe (v : Input ℓ → ℝ) : (moment ℓ).safe v :=
  UniformDyadic.sumExpr_safe (fun _ => ⟨trivial,trivial⟩)

theorem registers_eq (F : Classes ℓ) (B : ℝ) (g : Given) (hδ : 0 < δ)
    (hx : InBox δ R x.fit) (i : Index ℓ n) :
    registers F B g x (prepare i) =
      read x.fit (rawBlock g i x) (point g i x) F.weak F.strong B := by
  have hu := congrFun (UniformTrial.prepared F B hδ hx i)
  funext a
  cases a with
  | rawR => rfl
  | t =>
    have he := hu .t
    rw [Function.comp_apply] at he
    rw [registers,he]
    simp [UniformTrial.read,TrialSearch.candidate,TrialSearch.raw,grid,point,adjust,Work.raw]
  | weight j => exact hu (.weight j)
  | rate j => exact hu (.rate j)
  | rawQ j => exact hu (.rawQ j)
  | q j => exact hu (.q j)
  | r j => exact hu (.r j)
  | weak => exact hu .weak
  | strong => exact hu .strong
  | bound => exact hu .bound

theorem passes_iff (F : Classes ℓ) (B : ℝ) (g : Given) (i : Index ℓ n) (x : Args ℓ) :
    UniformTrial.passes (read x.fit (rawBlock g i x) (point g i x) F.weak F.strong B)
      (UniformTrial.tests ℓ) ↔
    pass g i x ∧ Valid x.fit (F.weak/2) F.strong B (point g i x) := by
  rw [UniformTrial.test_iff]
  have hh : ∀ j, (rawBlock g i x).2.1 j ≤ Real.sqrt 2 := fun _ => Real.sqrt_nonneg _
  rw [and_iff_right hh]
  rfl

end
end GraphClustering.UniformCandidate
