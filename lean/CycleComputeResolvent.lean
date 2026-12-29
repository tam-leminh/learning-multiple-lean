module

public import CycleComputeDegree

/-! Lemma 31. Differentiation of powers of LZ, with independently marked entries of the square matrix Z. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {α : Type} [Fintype α]

def lifted (L : Matrix α α ℝ) : Matrix α α (Poly (α × α)) := L.map C

/-- Mark all entries independently, including the two off-diagonal blocks. -/
def marked (L : Matrix α α ℝ) : Matrix α α (Poly (α × α)) :=
  L.map C * entries α α

theorem marked_apply (L : Matrix α α ℝ) (i j : α) :
    marked L i j = ∑ a, C (L i a) * X (a,j) := by
  rw [marked, Matrix.mul_apply]
  rfl

theorem marked_pd (L : Matrix α α ℝ) (i j a b : α) :
    pderiv (a,b) (marked L i j) = if j = b then C (L i a) else 0 := by
  rw [marked_apply]
  by_cases h : j = b <;> simp [Pi.single_apply, h]

theorem marked_deg (L : Matrix α α ℝ) (i j : α) :
    (marked L i j).totalDegree ≤ 1 := by
  rw [marked_apply]
  exact totalDegree_finsetSum_le fun x _ =>
    (totalDegree_mul ..).trans (by simp)

theorem marked_mul_pd (L : Matrix α α ℝ) (B : Matrix α α (Poly (α × α))) (i j a b : α) :
    pderiv (a,b) ((marked L * B) i j) =
      C (L i a) * B b j + ∑ l, marked L i l * pderiv (a,b) (B l j) := by
  simp only [Matrix.mul_apply, map_sum, pderiv_mul, marked_pd, ite_mul, zero_mul,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

variable [DecidableEq α]

theorem marked_pow_pd (L B : Matrix α α ℝ) (i j a b : α) (n : ℕ) :
    pderiv (a,b) (((marked L)^(n+1) * lifted B) i j) =
      ∑ r ∈ range (n+1), ((marked L)^r * lifted L) i a *
        ((marked L)^(n-r) * lifted B) b j := by
  induction n generalizing i with
  | zero =>
    rw [pow_one, marked_mul_pd]
    simp [lifted]
  | succ n ih =>
    rw [pow_succ' _ (n+1), Matrix.mul_assoc, marked_mul_pd, sum_range_succ' _ (n+1)]
    simp only [ih, mul_sum, Nat.succ_sub_succ_eq_sub, pow_zero, Matrix.one_mul, Nat.sub_zero,
      show lifted L i a = C (L i a) by rfl]
    rw [sum_comm (s := univ), add_comm]
    refine congrArg (fun z => z + C (L i a) * (marked L ^ (n+1) * lifted B) b j) ?_
    refine sum_congr rfl fun r _ => ?_
    rw [pow_succ' _ r, Matrix.mul_assoc, Matrix.mul_apply (M := marked L), sum_mul]
    exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

theorem marked_trace_pd (L : Matrix α α ℝ) (a b : α) (n : ℕ) :
    pderiv (a,b) (trace ((marked L)^(n+1))) = (n+1:ℕ) *
        ((marked L)^n * lifted L) b a := by
  have hid : lifted (1 : Matrix α α ℝ) = 1 := Matrix.map_one C (map_zero _) (map_one _)
  rw [trace, map_sum]
  simp only [diag_apply]
  have he (i : α) : pderiv (a,b) ((marked L ^ (n+1)) i i) =
      ∑ r ∈ range (n+1), (marked L^r * lifted L) i a * (marked L^(n-r)) b i := by
    simpa only [hid, Matrix.mul_one] using marked_pow_pd L 1 i i a b n
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ _r ∈ range (n+1), (marked L^n * lifted L) b a := by
      refine sum_congr rfl fun r hr => ?_
      have hr' : (marked L)^(n-r) * ((marked L)^r * lifted L) = (marked L)^n * lifted L := by
        rw [← Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel (show r ≤ n by simp at hr; omega)]
      rw [← hr', Matrix.mul_apply (M := marked L ^ (n-r))]
      exact sum_congr rfl fun _ _ => mul_comm ..
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end GraphClustering.Cycle.Compute
end
