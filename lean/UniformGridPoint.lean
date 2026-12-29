module

public import UniformGridBuild

/-! Programs for grid coordinates, approximate Poisson frequencies, and their squared error. -/

@[expose] public section
open Finset GraphClustering.NetFit GraphClustering.NetEval
namespace GraphClustering.UniformGrid

variable {ℓ d n : ℕ}

def digit (ℓ : ℕ) (hd : 0 < d) (hn : 0 < n) (i : Fin (d * (d*n))) :
    Build (ℓ := ℓ) (fun _ => (i.val:ℝ) / (↑(d*n:ℕ))) (digitWork d n) :=
  ((Build.nat ℓ i.val).div (Build.nat ℓ (d*n)) (fun _ => by positivity)).mono
    (by unfold digitWork; omega)

variable [NeZero ℓ]

def weightRaw (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) (i : Fin ℓ) :
    Build (ℓ := ℓ) (fun _ => raw (d*n) c i) (digitWork d n) :=
  if hi : i = 0 then ((Build.zero ℓ).mono (by unfold digitWork; omega)).congr
      fun _ => by simp [raw,hi]
  else (digit ℓ hd hn (c.1 ⟨i,hi⟩)).congr fun _ => by simp [raw,hi]

def weight (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) (i : Fin ℓ) :
    Build (ℓ := ℓ) (fun _ => (point (d*n) c).1 i) (pointWork ℓ d n) :=
  if hi : i = 0 then
    (((Build.one ℓ).sub (Build.sumFin (fun j _ => raw (d*n) c j)
      (weightRaw hd hn c))).mono (by unfold pointWork; omega)).congr
      fun _ => by simp [point,hi]
  else ((weightRaw hd hn c i).mono (by unfold pointWork; omega)).congr
    fun _ => by simp [point,hi]

def rate (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) (i : Fin ℓ) :
    Build (ℓ := ℓ) (fun _ => (point (d*n) c).2 i) (pointWork ℓ d n) :=
  (digit ℓ hd hn (c.2 i)).mono (by unfold pointWork; omega)

theorem phi_cost (A N k : ℕ) :
    (N * (1 + (A+(2*N+1)+1) + 1 + 1) + 1 + (k*(A+1)+1) + 1) +
      (k*(2*k+2)+1) + 1 ≤ 6 * kernelWork N 1 k * (A+1) := by
  unfold kernelWork
  ring_nf
  omega

def phi (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) (i : Fin ℓ) (k : ℕ) :
    Build (ℓ := ℓ) (fun _ => approxPhi (d*n) 1 ((point (d*n) c).2 i) k)
      (6 * kernelWork (d*n) 1 k * (pointWork ℓ d n+1)) := by
  let y := rate hd hn c i
  let base := (Build.one ℓ).sub (y.div (Build.nat ℓ (d*n)) (fun _ => by positivity))
  refine ((((base.pow (d*n)).mul (y.pow k)).div (Build.factorial ℓ k)
    (fun _ => by positivity)).mono (phi_cost _ _ _)).congr fun _ => ?_
  simp only [approxPhi,expApprox,pow_one]

theorem entry_cost (ℓ N k A : ℕ) (hk : k ≤ 2*ℓ) :
    ℓ*(A+6*kernelWork N 1 k*(A+1)+1+1)+1 ≤ 9*rowWork ℓ N 1 (2*ℓ)*(A+1) := by
  refine le_trans (b := 9*rowWork ℓ N 1 k*(A+1)) ?_
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (rowWork_mono ℓ N 1 hk)))
  have h : 1 ≤ kernelWork N 1 k := (Nat.le_add_left _ k).trans (work_bounds ℓ N 1 k).1
  unfold rowWork
  generalize kernelWork N 1 k = K at *
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h
  rw [hx]
  ring_nf
  omega

def entry (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) (k : Fin (2*ℓ)) :
    Build (ℓ := ℓ) (fun _ => approxFirst (d*n) 1 (point (d*n) c) k) (entryWork ℓ d n) :=
  (Build.sumFin (fun i _ => (point (d*n) c).1 i * approxPhi (d*n) 1 ((point (d*n) c).2 i) k.val)
    (fun i => (weight hd hn c i).mul (phi hd hn c i k.val))).mono
      (entry_cost ℓ (d*n) k.val (pointWork ℓ d n) k.isLt.le)

def scoreExpr (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) :
    Build (fun x => score x c) (scoreWork ℓ d n) :=
  Build.sumFin (fun k x => (approxFirst (d*n) 1 (point (d*n) c) k - x.2.2 k)^2)
    (fun k => ((entry hd hn c k).sub (Build.var (.freq k))).pow 2)

end GraphClustering.UniformGrid
