module

public import UniformFactorial
public import UniformMulti

/-! Assemble the Wick trace from the two shifted tables. At most four
ordered entries are differentiated. All scalar coefficients are built
from small natural numbers by field operations. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.Uniform

open Finset GraphClustering.Cycle GraphClustering.Cycle.Compute

variable {I ι κ : Type} {x : I → ℝ} {P : I → Prop} {B n m j : ℕ}

/-- The signed factorial coefficient of the ordered contraction. -/
def crossScalar (j : ℕ) : Expr I :=
  .div (.pow (.sub (.nat 0) .one) j) (factorial j)

theorem crossScalar_cert (hB : 10 ≤ B) (hj : j ≤ 4) :
    Cert x P B 5 (crossScalar j) ((-1:ℝ)^j / j.factorial) := by
  have hv : Cert x P B 4 (.pow (.sub (.nat 0) .one) j) ((-1:ℝ)^j) := by
    refine ⟨by simp [Expr.eval],⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩,?_⟩
    simp only [Expr.cost]
    exact le_trans (by omega : _ ≤ B) (Nat.le_self_pow (by decide) _)
  exact hv.div (factorial_cert hB (by omega)) hB (by positivity)

def traceScalar : Expr I := .div (.sub (.nat 0) .one) (.nat 2)

theorem traceScalar_cert (hB : 10 ≤ B) :
    Cert x P B 1 traceScalar (-(2:ℝ)⁻¹) := by
  refine ⟨by simp [traceScalar, Expr.eval, div_eq_mul_inv], ?_, ?_, ?_⟩
  · simp [traceScalar, Expr.safe, Expr.eval]
  · simp [traceScalar, Uses]
  · simp only [traceScalar, Expr.cost, pow_one]
    omega

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Ordered ι] [Ordered κ]

/-- Enumerating functions permits repeated positions. The order of
enumeration is fixed by the index orders. -/
def crossExpr (f g : ℕ → (ι × κ → ℕ) → Expr I) (n m j : ℕ) : Expr I :=
  .mul (crossScalar j) (.sum fun a : Fin j → ι × κ =>
    .mul (multiExpr n (f n) a) (multiExpr m (g m) a))

theorem crossExpr_cert (H : Matrix ι ι ℝ) (y : ι × κ → ℝ)
    (hB : 10 ≤ B) (hα : 2 * (Fintype.card ι + Fintype.card κ) ≤ B)
    (f g : ℕ → (ι × κ → ℕ) → Expr I)
    (hf : ∀ t : ι × κ → ℕ, (∀ i, t i ≤ 4*B) →
      Cert x P B 30 (f n t) (W (fun i => y i + t i) (num κ H n)))
    (hg : ∀ t : ι × κ → ℕ, (∀ i, t i ≤ 4*B) →
      Cert x P B 30 (g m t) (W (fun i => y i + t i) (den κ H m)))
    (hn : n+1 ≤ B) (hm : m+1 ≤ B) (hj : j ≤ 4) :
    Cert x P B 53 (crossExpr f g n m j)
      (contraction y (num κ H n) j (den κ H m)) := by
  have hc : Fintype.card (Fin j → ι × κ) ≤ B^8 := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hd : Fintype.card ι * Fintype.card κ ≤ B^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact (Nat.pow_le_pow_left hd j).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega))
  rw [contraction_apply, crossExpr]
  refine Cert.mul (e := 52) ((crossScalar_cert hB hj).mono hB (by decide)) ?_ hB
  refine Cert.sum (e := 43) (d := 8) (fun a => ?_) hB hc
  refine Cert.mul (e := 42) ?_ ?_ hB
  · exact (cert_multi _ (num_deg κ H n) hB hn (e := 30) (by decide)
      (f n) a hj y hf).mono hB (by omega)
  · exact (cert_multi _ (den_deg κ H m) hB hm (e := 30) (by decide)
      (g m) a hj y hg).mono hB (by omega)

/-- The unnormalized trace, including the constant polynomial at order zero. -/
def outer (f g : ℕ → (ι × κ → ℕ) → Expr I) (k : ℕ) : Expr I :=
  if k = 0 then .nat (Fintype.card ι) else
    .mul traceScalar (.sum fun j : Fin (2*k+1) =>
      .mul (.nat j.val) (.sum fun l : Fin 5 => crossExpr f g j.val (2*k-j.val) l.val))

theorem outer_cert (H : Matrix ι ι ℝ) (hs : H.IsSymm) (y : ι × κ → ℝ)
    (hB : 10 ≤ B) (hα : 2 * (Fintype.card ι + Fintype.card κ) ≤ B)
    (f g : ℕ → (ι × κ → ℕ) → Expr I)
    (hf : ∀ n : ℕ, n+1 ≤ B → ∀ t : ι × κ → ℕ, (∀ i, t i ≤ 4*B) →
      Cert x P B 30 (f n t) (W (fun i => y i + t i) (num κ H n)))
    (hg : ∀ n : ℕ, n+1 ≤ B → ∀ t : ι × κ → ℕ, (∀ i, t i ≤ 4*B) →
      Cert x P B 30 (g n t) (W (fun i => y i + t i) (den κ H n)))
    (k : ℕ) (hk : 2*k+1 ≤ B) :
    Cert x P B 60 (outer f g k) (W y (tracePolynomial κ H k)) := by
  rcases k.eq_zero_or_pos with hz|hp
  · subst k
    have hzero : W y (tracePolynomial κ H 0) = (Fintype.card ι : ℝ) := by
      rw [tracePolynomial, pow_zero, Matrix.trace_one, W,
        ← map_natCast (MvPolynomial.C : ℝ →+* Poly (ι × κ)), heat_C]
    rw [hzero, outer, ite_eq_left rfl]
    exact (Cert.nat (by omega)).mono hB (by decide)
  rw [outer, ite_eq_right hp.ne', W_trace H hs y k hp, ← Fin.sum_univ_eq_sum_range]
  refine Cert.mul (e := 59) ((traceScalar_cert hB).mono hB (by decide)) ?_ hB
  refine Cert.sum (e := 57) (d := 1) (fun j => ?_) hB (by rwa [Fintype.card_fin,pow_one])
  rw [← Fin.sum_univ_eq_sum_range]
  refine Cert.mul (e := 56) ((Cert.nat (by omega)).mono hB (by decide)) ?_ hB
  refine Cert.sum (e := 54) (d := 1) (fun l => ?_) hB (by rw [Fintype.card_fin,pow_one]; omega)
  exact (crossExpr_cert H y hB hα f g (hf _ (by omega)) (hg _ (by omega))
    (by omega) (by omega) (by omega)).mono hB (by decide)

end GraphClustering.Uniform
