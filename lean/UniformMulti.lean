module

public import UniformCert
public import CycleComputeCross

/-! The outer mixed derivatives of corrected polynomials. The evaluator
takes only nonnegative integer translations of the input coordinates. -/

@[expose] public section
open Finset GraphClustering.Cycle.Compute
namespace GraphClustering.Uniform

variable {I σ : Type} [Fintype σ] [DecidableEq σ]
variable {x : I → ℝ} {P : I → Prop} {B e n j : ℕ}

def addMultiShift (t : σ → ℕ) (i : σ) (z : ℕ) (r : σ) : ℕ :=
  t r + if r = i then z else 0

def multiShift (n : ℕ) (f : (σ → ℕ) → Expr I) :
    {j : ℕ} → (Fin j → σ) → (σ → ℕ) → Expr I
  | 0, _, t => f t
  | _+1, a, t => Expr.sum fun z : Fin (n+1) =>
    .mul (.weight n 1 z) (multiShift n f (Fin.tail a) (addMultiShift t (a 0) z.val))

/-- A mixed partial derivative table entry, including repeated indices. -/
def multiExpr (n : ℕ) (f : (σ → ℕ) → Expr I) {j : ℕ} (a : Fin j → σ) : Expr I :=
  multiShift n f a (fun _ => 0)

private theorem cert_shift (Q : Poly σ) (hQ : Q.totalDegree ≤ n) (hB : 10 ≤ B)
    (hn : n+1 ≤ B) (he : 10 ≤ e) (f : (σ → ℕ) → Expr I) (a : Fin j → σ)
    (y : σ → ℝ) (hf : ∀ t : σ → ℕ, (∀ i, t i ≤ 4*B) →
      Cert x P B e (f t) (W (fun i => y i + t i) Q))
    (t : σ → ℕ) (ht : ∀ i, t i + j*B ≤ 4*B) :
    Cert x P B (e+3*j) (multiShift n f a t) (W (fun i => y i + t i) (multi a Q)) := by
  induction j generalizing t with
  | zero =>
    simp only [multiShift,multi_zero,mul_zero,add_zero] at *
    exact hf t (fun i => by have := ht i; omega)
  | succ j ih =>
    let u := fun i => y i + t i
    have hh : W u (multi a Q) = ∑ z : Fin (n+1),
        weights n 1 z * W (bump u (a 0) z.val) (multi (Fin.tail a) Q) := by
      rw [multi_succ, multi_pd]
      simpa only [Function.iterate_one,Nat.factorial_one,Nat.cast_one,one_mul] using
        W_pd 1 u (a 0) _ ((multi_deg (Fin.tail a) Q).trans hQ)
    rw [show e+3*(j+1) = e+3*j+1+1+1 by omega, multiShift]
    refine Cert.congr (Cert.sum (g := fun z : Fin (n+1) =>
      weights n 1 z * W (bump u (a 0) z.val) (multi (Fin.tail a) Q)) ?_
        hB (by rw [Fintype.card_fin,pow_one]; exact hn)) hh.symm
    intro z
    refine Cert.mul ((Cert.weight hB hn).mono hB (by omega : 10 ≤ e+3*j)) ?_ hB
    have hz (r : σ) : addMultiShift t (a 0) z.val r + j*B ≤ 4*B := by
      have hr := ht r
      rw [Nat.succ_mul] at hr
      unfold addMultiShift
      split <;> omega
    have hu : (fun r => y r + (addMultiShift t (a 0) z.val r : ℝ)) = bump u (a 0) z.val := by
      ext r
      simp only [addMultiShift, bump, u, Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_assoc]
    exact (ih (Fin.tail a) _ hz).congr (by rw [hu])

/-- Through order four, translations up to 4B suffice at every coordinate.
One interpolation layer adds at most three to the arithmetic exponent. -/
theorem cert_multi (Q : Poly σ) (hQ : Q.totalDegree ≤ n) (hB : 10 ≤ B)
    (hn : n+1 ≤ B) (he : 10 ≤ e) (f : (σ → ℕ) → Expr I) (a : Fin j → σ)
    (hj : j ≤ 4) (y : σ → ℝ) (hf : ∀ t : σ → ℕ, (∀ i, t i ≤ 4*B) →
      Cert x P B e (f t) (W (fun i => y i + t i) Q)) :
    Cert x P B (e+3*j) (multiExpr n f a) (W y (multi a Q)) := by
  simpa only [Nat.cast_zero, add_zero, multiExpr] using
    cert_shift Q hQ hB hn he f a y hf (fun _ => 0)
      (fun _ => by rw [zero_add]; exact Nat.mul_le_mul_right B hj)

end GraphClustering.Uniform
