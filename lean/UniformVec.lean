module

public import UniformVecBase

/-! Coordinate expressions for vectors, matrices, and the normalization
fallback. Every bound is per entry, including the branch tests. -/

@[expose] public section
namespace GraphClustering.UniformVec

open NetEval UniformDyadic ContinuousLinearMap
open scoped RealInnerProductSpace
open Probe (E Op Rect)

variable {ι : Type} {ρ : ι → ℝ} {n p k a b c : ℕ} {x : ℝ} {f : Expr ι}
  {u v w : E n} {r s t : V ι n}
  {H G : Op n} {P Q : M ι n n} {A : Rect n p} {T : M ι n p}

def inner (r s : V ι n) : Expr ι :=
  sumExpr n fun i => .mul (r i) (s i)

def applyMat (T : M ι n p) (v : V ι p) : V ι n :=
  fun i => inner v (T i)

def adj (T : M ι n p) : M ι p n := fun i j => T j i

def smul (f : Expr ι) (r : V ι n) : V ι n := fun i => .mul f (r i)

def sub (r s : V ι n) : V ι n := fun i => .sub (r i) (s i)

def mul (P Q : M ι n n) : M ι n n :=
  fun i j => applyMat P (fun t => Q t j) i

def trace (P : M ι n n) : Expr ι := sumExpr n fun i => P i i

def oneMat (ι : Type) (n : ℕ) : M ι n n := fun i j => if i = j then .one else .zero

def cutMat (k : ℕ) (q : Fin k → V ι n) : M ι n n :=
  fun i j => .sub (oneMat ι n i j) (inner (fun l => q l j) (fun l => q l i))

def norm (r : V ι n) : Expr ι := root (inner r r)

def branch (r s t : V ι n) : V ι n := fun i => .branch (norm r) .zero (s i) (t i)

def coordinate (P : M ι n n) : List (Fin n) → V ι n
  | [] => fun _ => .zero
  | j :: js =>
    let q := fun i => P i j
    branch q (coordinate P js) q

def unit (r : V ι n) : V ι n := smul (inv (norm r)) r

def normal (r : V ι n) (P : M ι n n) : V ι n :=
  unit (branch r (coordinate P (List.finRange n)) r)

theorem Vec.mono (hr : Vec ρ r a u) (h : a ≤ b) : Vec ρ r b u :=
  fun i => (hr i).mono h

theorem Mat.mono (hT : Mat ρ T a A) (h : a ≤ b) : Mat ρ T b A :=
  fun i j => (hT i j).mono h

theorem Vec.inner (hr : Vec ρ r a u) (hs : Vec ρ s b v) :
    S ρ (inner r s) (dot n a b) ⟪u,v⟫ := by
  rw [← Replicate.inner_dot,dotProduct]
  exact S.sum (fun i => (hr i).mul (hs i))

theorem Mat.apply (hT : Mat ρ T a A) {q : V ι p} {z : E p} (hq : Vec ρ q b z) :
    Vec ρ (applyMat T q) (dot p b a) (A z) := by
  intro i
  rw [TrialCost.apply_coord]
  exact S.sum (fun j => (hq j).mul (hT i j))

theorem Mat.adj (hT : Mat ρ T a A) : Mat ρ (adj T) a (adjoint A) :=
  fun i j => (hT j i).congr (TrialCost.adjoint_coord _ _ _).symm

theorem Vec.smul (hf : S ρ f a x) (hr : Vec ρ r b u) :
    Vec ρ (smul f r) (a+b+1) (x • u) := fun i => hf.mul (hr i)

theorem Vec.sub (hr : Vec ρ r a u) (hs : Vec ρ s b v) :
    Vec ρ (sub r s) (a+b+1) (u-v) := fun i => (hr i).sub (hs i)

theorem Mat.mul (hP : Mat ρ P a H) (hQ : Mat ρ Q b G) :
    Mat ρ (mul P Q) (dot n b a) (H*G) :=
  fun i j => hP.apply (z := G (TrialCost.e j)) (q := fun k => Q k j) (fun k => hQ k j) i

theorem Mat.trace (hP : Mat ρ P a H) :
    S ρ (trace P) (n*(a+1)+1) (Probe.tr H) := by
  rw [TrialCost.trace_coord]
  exact S.sum (fun i => hP i i)

theorem oneMat_ok (ρ : ι → ℝ) (n : ℕ) : Mat ρ (oneMat ι n) 1 1 := by
  intro i j
  change S ρ _ _ (TrialCost.e j i)
  by_cases h : i = j
  · simpa [oneMat,h,TrialCost.e] using S.one ρ
  · simpa [oneMat,h,TrialCost.e,PiLp.single_apply] using S.zero ρ

theorem mat_cut {q : Fin k → V ι n} {p : ℕ → E n}
    (hq : ∀ l, Vec ρ (q l) a (p l.val)) :
    Mat ρ (cutMat k q) (dot k a a + 2) (Probe.cut k p) := by
  intro i j
  rw [TrialCost.cut_coord,← Fin.sum_univ_eq_sum_range]
  have h : S ρ (inner (fun l => q l j) (fun l => q l i)) (dot k a a)
      (∑ l : Fin k, p l.val j * p l.val i) :=
    S.sum (fun l => (hq l j).mul (hq l i))
  rw [show dot k a a + 2 = 1 + dot k a a + 1 by omega]
  exact (oneMat_ok ρ n i j).sub h

theorem Vec.norm (hr : Vec ρ r a u) :
    S ρ (norm r) (rootCost (dot n a a)) ‖u‖ :=
  (hr.inner hr).root.congr (by rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _) ])

theorem Vec.branch (hr : Vec ρ r a u) (hs : Vec ρ s b v) (ht : Vec ρ t c w) :
    Vec ρ (branch r s t) (rootCost (dot n a a) + 1 + b + c + 1)
      (if u = 0 then v else w) := by
  intro i
  refine (hr.norm.branch (S.zero ρ) (hs i) (ht i)).congr ?_
  by_cases he : u = 0 <;> simp [he]

theorem Mat.coordinate (hP : Mat ρ P a H) (l : List (Fin n)) :
    Vec ρ (coordinate P l) (l.length * coordCost n a + 1) (Probe.coordinate H l) := by
  induction l with
  | nil => intro i; simpa [UniformVec.coordinate, Probe.coordinate] using S.zero ρ
  | cons j l ih =>
    let q := fun i => P i j
    have hv : Vec ρ q a (H (TrialCost.e j)) := fun i => hP i j
    rw [List.length_cons,Nat.succ_mul,
      show l.length * coordCost n a + coordCost n a + 1 =
        rootCost (dot n a a) + 1 + (l.length * coordCost n a + 1) + a + 1 by
          unfold coordCost; omega]
    rw [Probe.coordinate]
    rw [show (fun a b : Fin n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin n)) from Subsingleton.elim _ _]
    exact hv.branch ih hv

theorem Vec.unit (hr : Vec ρ r a u) :
    Vec ρ (unit r) (unitCost n a) (Probe.unitize u) :=
  Vec.smul hr.norm.inv hr

theorem Vec.normal (hr : Vec ρ r a u) {w : ℕ → E n}
    (hP : Mat ρ P b (Probe.cut k w)) :
    Vec ρ (normal r P) (normCost n a b) (Probe.normalize k w u) := by
  have h := hP.coordinate (List.finRange n)
  rw [List.length_finRange] at h
  exact (hr.branch h hr).unit

end GraphClustering.UniformVec
