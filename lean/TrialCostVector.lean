module

public import TrialCostRun
public import ReplicateMatrix
public import ProbeScore

/-! Coordinate operations for the probe, including the deterministic choice at zero. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialCost

open Probe ContinuousLinearMap InnerProductSpace Real
open scoped RealInnerProductSpace

variable {X : Type} {S T : Set (X → ℝ)} {n p k a b c : ℕ}
  {u v : X → E n} {M : X → Rect n p} {H : X → Op n} {f : X → ℝ}


def e (i : Fin n) : E n := EuclideanSpace.single i 1

theorem e_inner (i : Fin n) (v : E n) : ⟪e i, v⟫ = v i := by
  simp [e, EuclideanSpace.inner_single_left]

theorem expand (v : E n) : ∑ i, v i • e i = v := by
  apply ext_inner_right ℝ
  intro w
  rw [sum_inner,← Replicate.inner_dot v w]
  simp only [real_inner_smul_left,e_inner,dotProduct]

theorem apply_coord (M : Rect n p) (x : E p) (i : Fin n) :
    M x i = ∑ j, x j * M (e j) i := by
  calc
    M x i = ⟪e i,M (∑ j, x j • e j)⟫ := by rw [expand,e_inner]
    _ = _ := by simp only [map_sum,map_smul,inner_sum,real_inner_smul_right,e_inner]

theorem adjoint_coord (M : Rect n p) (i : Fin p) (j : Fin n) :
    adjoint M (e j) i = M (e i) j := by
  rw [← e_inner,adjoint_inner_right,real_inner_comm,e_inner]

theorem entry_coord (H : Op n) (i j : Fin n) :
    Replicate.entries H i j = H (e j) i := by
  have he := congrFun (Replicate.entries_apply H (e j)) i
  simpa [Matrix.mulVec,dotProduct,e,PiLp.single_apply] using he

theorem trace_coord (H : Op n) : tr H = ∑ i, H (e i) i := by
  rw [← Replicate.trace_entries]
  simp only [Matrix.trace,Matrix.diag_apply,entry_coord]

def Vec (S : Set (X → ℝ)) (b : ℕ) (u : X → E n) :=
  ∀ i, Can S b (fun x => u x i)

def Mat (S : Set (X → ℝ)) (b : ℕ) (H : X → Rect n p) :=
  ∀ i j, Can S b (fun x => H x (e j) i)

def dot (n a b : ℕ) := n * (a+b+1+1)

theorem Vec.inner (hu : Vec S a u) (hv : Vec S b v) :
    Can S (dot n a b) (fun x => ⟪u x,v x⟫) := by
  simp only [← Replicate.inner_dot,dotProduct]
  exact Can.sum_fin n (fun i x => u x i * v x i) fun i => (hu i).mul (hv i)

theorem Mat.apply (hM : Mat S a M) {v : X → E p} (hv : Vec S b v) :
    Vec S (dot p b a) (fun x => M x (v x)) := by
  intro i
  exact (Can.sum_fin p (fun j x => v x j * M x (e j) i)
    (fun j => (hv j).mul (hM i j))).congr fun _ => (apply_coord _ _ _).symm

theorem Mat.adj (hM : Mat S a M) : Mat S a (fun x => adjoint (M x)) :=
  fun i j => (hM j i).congr fun _ => (adjoint_coord _ _ _).symm

theorem Vec.const (S : Set (X → ℝ)) (v : E n) : Vec S 0 (fun _ => v) :=
  fun i => Can.const S (v i)

theorem Vec.smul (hf : Can S a f) (hu : Vec S b u) :
    Vec S (a+b+1) (fun x => f x • u x) := fun i => hf.mul (hu i)

theorem Vec.sub (hu : Vec S a u) (hv : Vec S b v) :
    Vec S (a+b+1) (fun x => u x - v x) := fun i => (hu i).sub (hv i)

theorem Vec.norm (hu : Vec S a u) : Can S (dot n a a + 1) (fun x => ‖u x‖) := by
  refine (hu.inner hu).root.congr ?_
  intro x
  rw [real_inner_self_eq_norm_sq,sqrt_sq (norm_nonneg _)]

theorem Vec.branch {w : X → E n} (hu : Vec S a u) (hv : Vec S b v) (hw : Vec S c w) :
    Vec S (dot n a a + 1 + 0 + b + c + 1) (fun x => if u x = 0 then v x else w x) := by
  intro i
  refine (hu.norm.branch (Can.const S 0) (hv i) (hw i)).congr fun x => ?_
  by_cases h : u x = 0 <;> simp [h]

theorem Mat.mul {G : X → Op n} (hH : Mat S a H) (hG : Mat S b G) :
    Mat S (dot n b a) (fun x => H x * G x) :=
  fun i j => hH.apply (v := fun x => G x (e j)) (fun t => hG t j) i

theorem Mat.trace (hH : Mat S a H) : Can S (n*(a+1)) (fun x => tr (H x)) :=
  (Can.sum_fin n (fun i x => H x (e i) i) fun i => hH i i).congr fun _ => (trace_coord _).symm

theorem Mat.save (hM : Mat S a M) :
    ∃ T, Run S (n*p*a) T ∧ ∀ i j, (fun x => M x (e j) i) ∈ T := by
  obtain ⟨T,ht,he⟩ := Can.all (fun r : Fin n × Fin p => fun x => M x (e r.2) r.1)
    (fun r => hM _ _)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at ht
  exact ⟨T,ht,fun i j => he (i,j)⟩

theorem Vec.save (hu : Vec S a u) :
    ∃ T, Run S (n*a) T ∧ ∀ i, (fun x => u x i) ∈ T := by
  obtain ⟨T,ht,he⟩ := Can.all (fun i x => u x i) hu
  rw [Fintype.card_fin] at ht
  exact ⟨T,ht,he⟩

def coordCost (n a : ℕ) := dot n a a + 1 + a + 1

theorem Mat.coordinate (hH : Mat S a H) (l : List (Fin n)) :
    Vec S (l.length * coordCost n a) (fun x => Probe.coordinate (H x) l) := by
  induction l with
  | nil => simpa only [List.length_nil,zero_mul,Probe.coordinate] using Vec.const S (0 : E n)
  | cons j l ih =>
    have hv : Vec S a (fun x => H x (e j)) := fun i => hH i j
    rw [List.length_cons,Nat.succ_mul]
    intro i
    rw [show l.length * coordCost n a + coordCost n a =
          dot n a a + 1 + 0 + l.length * coordCost n a + a + 1 by unfold coordCost; omega]
    refine (hv.branch ih hv i).congr fun x => ?_
    simp only [Probe.coordinate,e]
    apply congrArg (fun z : E n => z i)
    rw [show (fun a b : Fin n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin n)) from Subsingleton.elim _ _]
    congr 1

def selectCost (n a b : ℕ) := dot n a a + 1 + n * coordCost n b + a + 1

def unitCost (n a : ℕ) := dot n a a + 1 + 1 + a + 1

def normCost (n a b : ℕ) := unitCost n (selectCost n a b)

theorem Vec.unit (hu : Vec S a u) : Vec S (unitCost n a) (fun x => unitize (u x)) :=
  Vec.smul hu.norm.inv hu

theorem Vec.normal (hu : Vec S a u) {w : X → ℕ → E n}
    (hw : Mat S b (fun x => cut k (w x))) :
    Vec S (normCost n a b) (fun x => normalize k (w x) (u x)) := by
  have hh := hw.coordinate (List.finRange n)
  rw [List.length_finRange] at hh
  exact (hu.branch hh hu).unit

theorem cut_coord (k : ℕ) (w : ℕ → E n) (i j : Fin n) :
    cut k w (e j) i = e j i - ∑ l ∈ range k, w l j * w l i := by
  rw [← e_inner,cut_apply,inner_sub_right,e_inner,inner_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp [e,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right]

theorem mat_cut {w : X → ℕ → E n} (hw : ∀ l < k, Vec S 0 (fun x => w x l)) :
    Mat S (k*2+1) (fun x => cut k (w x)) := by
  intro i j
  have hs := Can.sum (range k) (fun l x => w x l j * w x l i)
    (fun l hl => (hw l (mem_range.mp hl) j).mul (hw l (mem_range.mp hl) i))
  rw [card_range] at hs
  have hu := (Can.const S (e j i)).sub hs
  rw [zero_add] at hu
  exact hu.congr (fun _ => (cut_coord _ _ _ _).symm)

end GraphClustering.TrialCost
end
