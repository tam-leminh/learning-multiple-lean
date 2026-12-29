module

public import LocalAtom
public import PairExperiment

/-! The finite path statistic as a symmetric quadratic form. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Matrix Finset GraphClustering.Degree
open scoped Classical

namespace GraphClustering.LocalLaw

variable {n ℓ : ℕ}

def atomEntry (a : Atom) (g : Graph n) (i k : Fin n) : ℝ :=
  ∑ f : Place a n, if f 0 = i ∧ f (Fin.last a.1) = k then hit a f g else 0

def directed (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) : Path.Mat n :=
  Matrix.of fun i k => ∑ a ∈ s, w a * atomEntry a g i k

def localMatrix (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) : Path.Mat n :=
  Matrix.of fun i k => (directed s w g i k + directed s w g k i) / 2

theorem localMatrix_symm (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) :
    (localMatrix s w g).IsSymm := by
  ext i k
  simp only [localMatrix, Matrix.transpose_apply, Matrix.of_apply, add_comm]

theorem atomEntry_pair (a : Atom) (g : Graph n) (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ k, atomEntry a g i k * F i k =
      ∑ f : Place a n, hit a f g * F (f 0) (f (Fin.last a.1)) := by
  simp only [atomEntry, sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Place a n)))]
  apply sum_congr rfl
  intro f _
  rw [sum_eq_single (f 0), sum_eq_single (f (Fin.last a.1))]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem directed_pair (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ k, directed s w g i k * F i k =
      ∑ a ∈ s, w a * ∑ f : Place a n, hit a f g * F (f 0) (f (Fin.last a.1)) := by
  simp only [directed, Matrix.of_apply, sum_mul, mul_assoc]
  simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := s)]
  simp only [← mul_sum, atomEntry_pair]

theorem localMatrix_form (s : Finset Atom) (w : Atom → ℝ) (g : Graph n) (x : Path.Vec n) :
    Path.form (localMatrix s w g) x =
      ∑ a ∈ s, w a * ∑ f : Place a n, hit a f g * (x (f 0) * x (f (Fin.last a.1))) := by
  rw [← directed_pair s w g (fun i k => x i * x k)]
  let F := fun i k => directed s w g i k * (x i * x k)
  calc
    _ = ∑ i, ∑ k, (F i k + F k i) / 2 := by
      simp only [Path.form, dotProduct, Matrix.mulVec, mul_sum, localMatrix, Matrix.of_apply]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      unfold F
      ring
    _ = ((∑ i, ∑ k, F i k) + (∑ i, ∑ k, F k i)) / 2 := by
      simp only [← sum_div, sum_add_distrib]
    _ = _ := by rw [sum_comm (f := fun i k => F k i), add_self_div_two]

theorem localMatrix_signal (s : Finset Atom) (w : Atom → ℝ) (ν : ℝ)
    (v : PairTest.Vertex n ℓ) (hb : ∀ i, 0 ≤ v.2 i) :
    ν * Path.form (localMatrix s w v.1.2.1) (PairTest.loadingVector v) =
      ν * ∑ a ∈ s, w a * signalStat a v := by
  have h (i : Fin n) :
      PairTest.loadingVector v i = signedRoot v i / Real.sqrt n := by
    simp only [PairTest.loadingVector, Path.signal, signedRoot, sign,
      Real.sqrt_div (hb i), mul_div_assoc]
  rw [localMatrix_form]
  simp only [signalStat, h, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [← mul_div_assoc, ← mul_assoc, ← sum_div]

end GraphClustering.LocalLaw
end
