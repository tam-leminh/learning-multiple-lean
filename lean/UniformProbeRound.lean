module

public import UniformProbeState
public import UniformVec

/-! Probe instructions reading only past directions. -/

@[expose] public section
namespace GraphClustering.UniformProbe

open UniformVec
open Probe (E Op Rect Hist)
variable {n p : ℕ}

def kMat (n p : ℕ) : M (Slot n p) n n := fun i j => .var (.K i j)
def mMat (n p : ℕ) : M (Slot n p) n p := fun i j => .var (.M i j)
def temp (n p : ℕ) : V (Slot n p) n := fun j => .var (.temp j)
def qi (p : ℕ) (i : Fin n) : V (Slot n p) p := fun j => .var (.Q i.castSucc j)

def left (p : ℕ) (i : Fin n) : M (Slot n p) n n :=
  cutMat i.val fun l j => .var (.W (Fin.castLE i.isLt.le l) j)

def right (p : ℕ) (i : Fin n) : M (Slot n p) p p :=
  cutMat (i.val+1) fun l j => .var (.Q (Fin.castLE (Nat.succ_le_succ i.isLt.le) l) j)

def scale (ι : Type) (n : ℕ) := inv (root (constNat ι n))

def project (p : ℕ) (i : Fin n) : Code (Slot n p) n :=
  applyMat (left p i) (smul (scale _ n) (applyMat (mMat n p) (qi p i)))

def turn (p : ℕ) (i : Fin n) : Code (Slot n p) n :=
  normal (applyMat (left p i) (applyMat (kMat n p) (temp n p))) (left p i)

def advance (p : ℕ) (i : Fin n) : Code (Slot n p) p :=
  normal (applyMat (right p i)
    (smul (scale _ p) (applyMat (adj (mMat n p)) (temp n p)))) (right p i)

def ratio (ι : Type) (n p : ℕ) :=
  inv (root (quot (constNat ι p) (constNat ι n)))

def score (p : ℕ) (i : Fin n) : NetEval.Expr (Slot n p) :=
  .mul (ratio _ n p)
    (.sub (inner (temp n p) (applyMat (kMat n p) (temp n p)))
      (quot (trace (mul (left p i) (mul (kMat n p) (left p i)))) (constNat _ n)))

def round (p : ℕ) (i : Fin n) : Round n p :=
  ⟨project p i,turn p i,advance p i,score p i⟩

def seed (p : ℕ) : Code (Fin p) p := normal (fun i => .var i) (oneMat _ p)

def body (n p : ℕ) : Body n p := ⟨seed p,round p⟩

def seedCost (p : ℕ) := normCost p 1 1
def scaleCost (n : ℕ) := invCost (rootCost (2*n+1))
def cutCost (n : ℕ) := dot n 1 1 + 2
def productCost (n p : ℕ) := dot n (scaleCost n + dot p 1 1 + 1) (cutCost n)
def turnCost (n : ℕ) := normCost n (dot n (dot n 1 1) (cutCost n)) (cutCost n)
def advanceCost (n p : ℕ) :=
  normCost p (dot p (scaleCost p + dot n 1 1 + 1) (cutCost n)) (cutCost n)
def ratioCost (n p : ℕ) := invCost (rootCost (2*p+1+invCost (2*n+1)+1))
def traceCost (n : ℕ) := n * (dot n (dot n (cutCost n) 1) (cutCost n) + 1) + 1
def scoreCost (n p : ℕ) :=
  ratioCost n p + (dot n 1 (dot n 1 1) + (traceCost n + invCost (2*n+1) + 1) + 1) + 1

theorem seed_ok (x : E p) : Vec (row x) (seed p) (seedCost p) (TrialSearch.start x) := by
  have hu : Vec (row x) (fun i => .var i) 1 x := fun i => S.var _ i
  have hm : Mat (row x) (oneMat _ p) 1 (Probe.cut 0 (0 : ℕ → E p)) := by
    have hz : Probe.cut 0 (0 : ℕ → E p) = 1 := by
      ext u i
      simp [Probe.cut_apply]
    rw [hz]
    exact oneMat_ok _ _
  exact hu.normal hm

theorem scale_ok {ι : Type} (ρ : ι → ℝ) (n : ℕ) :
    S ρ (scale ι n) (scaleCost n) (Real.sqrt n)⁻¹ :=
  (constNat_ok ρ n).root.inv

theorem ratio_ok {ι : Type} (ρ : ι → ℝ) (n p : ℕ) :
    S ρ (ratio ι n p) (ratioCost n p) (Probe.ratio n p) :=
  ((constNat_ok ρ p).div (constNat_ok ρ n)).root.inv

variable {s : State n p} {z : Hist n p}

theorem left_ok (K : Op n) (X : Rect n p) (hs : Agrees s z) (a : Row n) (i : Fin n) :
    Mat (read (entries K) (entries X) s a) (left p i) (cutCost n) (Probe.leftP i.val z) := by
  refine (mat_cut (ι := Slot n p) (p := Probe.W z) (a := 1)
    (q := fun (l : Fin i.val) j => .var (.W (Fin.castLE i.isLt.le l) j)) ?_).mono ?_
  · intro l j
    exact (S.var (read (entries K) (entries X) s a) (.W (Fin.castLE i.isLt.le l) j)).congr (congrFun (hs.1 (Fin.castLE i.isLt.le l)) j)
  · simp only [cutCost,dot]
    omega

theorem right_ok (K : Op n) (X : Rect n p) (hs : Agrees s z) (a : Row n) (i : Fin n) :
    Mat (read (entries K) (entries X) s a) (right p i) (cutCost n) (Probe.rightP i.val z) := by
  refine (mat_cut (ι := Slot n p) (p := Probe.Q z) (a := 1)
    (q := fun (l : Fin (i.val+1)) j =>
      .var (.Q (Fin.castLE (Nat.succ_le_succ i.isLt.le) l) j)) ?_).mono ?_
  · intro l j
    exact (S.var (read (entries K) (entries X) s a)
      (.Q (Fin.castLE (Nat.succ_le_succ i.isLt.le) l) j)).congr (congrFun (hs.2 (Fin.castLE (Nat.succ_le_succ i.isLt.le) l)) j)
  · simp only [cutCost,dot]
    omega

end GraphClustering.UniformProbe
