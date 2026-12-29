module

public import UniformGridProgram

/-! Rational execution of the uniform degree fit. The conversion theorem
checks the actual output against the exact-real statistical estimator. -/

@[expose] public section
open Finset GraphClustering.NetFit GraphClustering.NetEval GraphClustering.Degree
namespace GraphClustering.UniformGrid

variable {ℓ n : ℕ} {α : Type}

/-- The interpreter cannot be applied to an expression containing a square root. -/
def evalRat (ρ : α → ℚ) : (e : Expr α) → basic e → ℚ
  | .var a, _ => ρ a
  | .zero, _ => 0
  | .one, _ => 1
  | .add u v, h => evalRat ρ u h.1 + evalRat ρ v h.2
  | .sub u v, h => evalRat ρ u h.1 - evalRat ρ v h.2
  | .mul u v, h => evalRat ρ u h.1 * evalRat ρ v h.2
  | .div u v, h => evalRat ρ u h.1 / evalRat ρ v h.2
  | .sqrt _, h => False.elim h
  | .branch a b u v, h => if evalRat ρ a h.1 ≤ evalRat ρ b h.2.1
      then evalRat ρ u h.2.2.1 else evalRat ρ v h.2.2.2

theorem evalRat_cast (ρ : α → ℚ) (e : Expr α) (h : basic e) :
    (evalRat ρ e h : ℝ) = e.eval (fun a => (ρ a : ℝ)) := by
  induction e with
  | var => rfl
  | zero => simp [evalRat,Expr.eval]
  | one => simp [evalRat,Expr.eval]
  | add u v hu hv => simp only [evalRat,Expr.eval,Rat.cast_add,hu,hv]
  | sub u v hu hv => simp only [evalRat,Expr.eval,Rat.cast_sub,hu,hv]
  | mul u v hu hv => simp only [evalRat,Expr.eval,Rat.cast_mul,hu,hv]
  | div u v hu hv => simp only [evalRat,Expr.eval,Rat.cast_div,hu,hv]
  | sqrt => exact False.elim h
  | branch a b u v ha hb hu hv =>
    rw [evalRat,Expr.eval,← ha h.1,← hb h.2.1,← hu h.2.2.1,← hv h.2.2.2]
    simp only [Rat.cast_le]
    split <;> rfl

def inputRat (δ R : ℚ) (z : Fin (2*ℓ) → ℚ) : Input ℓ → ℚ
  | .lower => δ
  | .upper => R
  | .freq k => z k

def scaleRat (δ R : ℚ) : ℕ := ⌈2 / δ⌉₊ + ⌈R + 1⌉₊ + 1

theorem scaleRat_pos (δ R : ℚ) : 0 < scaleRat δ R := Nat.succ_pos _

theorem scaleRat_cast (δ R : ℚ) : scaleRat δ R = scale (δ:ℝ) (R:ℝ) := by
  have h (x : ℚ) : ⌈x⌉₊ = ⌈(x:ℝ)⌉₊ := Nat.ceil_congr fun k => by norm_cast
  rw [scaleRat,scale,h (2/δ),h (R+1)]
  norm_num

abbrev RatParam (ℓ : ℕ) := (Fin ℓ → ℚ) × (Fin ℓ → ℚ)

noncomputable def castParam (x : RatParam ℓ) : Param ℓ :=
  (fun i => ↑(x.1 i), fun i => ↑(x.2 i))

def runRat (P : Program ℓ) (hb : P.basicOnly) (δ R : ℚ) (z : Fin (2*ℓ) → ℚ) :
    RatParam ℓ :=
  let ρ := inputRat δ R z
  (fun i => evalRat ρ (P.weight i) (hb i).1, fun i => evalRat ρ (P.rate i) (hb i).2)

theorem runRat_cast (P : Program ℓ) (hb : P.basicOnly) (δ R : ℚ) (z : Fin (2*ℓ) → ℚ) :
    castParam (runRat P hb δ R z) = P.eval (δ,R,fun k => ↑(z k)) := by
  have hr : (fun a => (inputRat δ R z a : ℝ)) = NetFit.read (δ,R,fun k => ↑(z k)) := by
    funext a
    cases a <;> rfl
  ext i <;> simp only [castParam,runRat,evalRat_cast,hr,Program.eval]

def degreeNat (g : Graph n) (i : Fin n) : ℕ :=
  ∑ e : Edge n, if (e.1 = i ∨ e.2 = i) ∧ g e = true then 1 else 0

def histogramRat (ℓ : ℕ) (g : Graph n) (k : Fin (2*ℓ)) : ℚ :=
  (∑ i, if degreeNat g i = k.val then (1:ℚ) else 0) / n

theorem histogramRat_cast (ℓ : ℕ) (g : Graph n) :
    (fun k => (histogramRat ℓ g k : ℝ)) = histogram ℓ g := by
  funext k
  simp only [histogramRat,histogram,freq,degreeNat,degree,Rat.cast_div,Rat.cast_sum,
    Rat.cast_natCast]
  refine congrArg (· / (n:ℝ)) (sum_congr rfl fun i _ => ?_)
  change (↑(show ℚ from if degreeNat g i = k.val then 1 else 0) : ℝ) =
    (if degreeNat g i = k.val then 1 else 0)
  by_cases hi : degreeNat g i = k.val <;> simp [hi]

variable [NeZero ℓ]

/-- The size and the two rational bounds suffice to generate the entire program. -/
def fitRat (δ R : ℚ) (hn : 0 < n) (z : Fin (2*ℓ) → ℚ) : RatParam ℓ :=
  runRat (program ℓ (scaleRat δ R) n (scaleRat_pos δ R) hn)
    (program_basic ℓ _ _) δ R z

theorem fitRat_cast (δ R : ℚ) (hn : 0 < n) (z : Fin (2*ℓ) → ℚ) :
    castParam (fitRat δ R hn z) = fit (δ:ℝ) (R:ℝ) n (fun k => ↑(z k)) := by
  rw [fitRat,runRat_cast,program_eval,scaleRat_cast]
  rfl

def graphFit (ℓ : ℕ) [NeZero ℓ] (δ R : ℚ) (hn : 0 < n) (g : Graph n) : RatParam ℓ :=
  fitRat δ R hn (histogramRat ℓ g)

theorem graphFit_cast (ℓ : ℕ) [NeZero ℓ] (δ R : ℚ) (hn : 0 < n) (g : Graph n) :
    castParam (graphFit ℓ δ R hn g) = fit (δ:ℝ) (R:ℝ) n (histogram ℓ g) := by
  rw [graphFit,fitRat_cast,histogramRat_cast]

def dyadicGraphFit (ℓ : ℕ) [NeZero ℓ] (δ R : ℚ) (g : Graph n) : RatParam ℓ :=
  fitRat δ R (UniformFit.mesh_pos n) (histogramRat ℓ g)

theorem dyadicGraphFit_cast (ℓ : ℕ) [NeZero ℓ] (δ R : ℚ) (g : Graph n) :
    castParam (dyadicGraphFit ℓ δ R g) = UniformFit.fit (δ:ℝ) (R:ℝ) n (histogram ℓ g) := by
  rw [dyadicGraphFit,fitRat_cast,histogramRat_cast]
  rfl

end GraphClustering.UniformGrid
