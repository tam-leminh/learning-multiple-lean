module

public import CycleComputeAlternating

/-! Lemma 31. Restrict the independently marked polynomial to the two transpose blocks. Marked column antisymmetry then gives the order-four bound in the rank-two signal direction. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {ι κ : Type}


abbrev Marks (ι κ : Type) := (ι ⊕ κ) × (ι ⊕ κ)

def mirror {R : Type} [Zero R] (a : ι × κ → R) : Marks ι κ → R
  | (.inl _, .inl _) => 0
  | (.inr _, .inr _) => 0
  | (.inl i, .inr j) => a (i,j)
  | (.inr j, .inl i) => a (i,j)

/-- Set the diagonal blocks to zero and use the same Y in both cross blocks. -/
def pull : Poly (Marks ι κ) →ₐ[ℝ] Poly (ι × κ) := aeval (mirror X)

theorem pull_X (e : Marks ι κ) : pull (X e) = mirror X e := by simp [pull]

theorem eval_pull (y : ι × κ → ℝ) (P : Poly (Marks ι κ)) :
    eval y (pull P) = eval (mirror y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add _ _ hp hq => simp [hp,hq]
  | mul_X _ e h =>
    rcases e with ⟨i|i,j|j⟩ <;> simp [pull_X, mirror, h]

variable [DecidableEq ι] [DecidableEq κ]

theorem pull_pd (i : ι) (j : κ) (P : Poly (Marks ι κ)) :
    pderiv (i,j) (pull P) = pull (pderiv (.inl i,.inr j) P + pderiv (.inr j,.inl i) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [pull]
  | add _ _ hp hq =>
    simp only [map_add, hp, hq]
    abel
  | mul_X p e h =>
    have he : pderiv (i,j) (pull (X e)) =
        pull (pderiv (.inl i,.inr j) (X e) + pderiv (.inr j,.inl i) (X e)) := by
      rcases e with ⟨k|k,l|l⟩ <;> simp [pull_X, mirror, Pi.single_apply, and_comm]
    rw [map_mul, pderiv_mul, h, he, pderiv_mul, pderiv_mul]
    simp only [map_add, map_mul]
    ring

variable [Fintype ι] [Fintype κ]

theorem pull_drift (a : ι × κ → ℝ) (P : Poly (Marks ι κ)) :
    drift a (pull P) = pull (drift (mirror a) P) := by
  simp only [drift_apply, Fintype.sum_prod_type, pull_pd, map_add, smul_add,
    sum_add_distrib, Fintype.sum_sum_type, mirror, zero_smul, sum_const_zero,
    zero_add, add_zero, map_sum, map_smul]
  rw [sum_comm (s := (univ : Finset κ)), add_comm]

theorem pull_drift_pow (a : ι × κ → ℝ) (P : Poly (Marks ι κ)) (j : ℕ) :
    (drift a ^ j) (pull P) = pull ((drift (mirror a) ^ j) P) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, pull_drift, pow_succ', mul_apply_eq_comp]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem mirror_pair (x : PairSpace ι κ → ℝ) :
    let u := fun a i => x (a,Sum.inl i)
    let v := fun a j => x (a,Sum.inr j)
    let U := fun a => Sum.elim (u a) (0 : κ → ℝ)
    let V := fun a => Sum.elim (0 : ι → ℝ) (v a)
    mirror (pairEntry x) =
      (outer (U false) (V false) + outer (V false) (U false)) +
      (outer (U true) (V true) + outer (V true) (U true)) := by
  dsimp only
  ext ⟨i|i,j|j⟩ <;> simp [outer, mirror, pairEntry] <;> ring

theorem drift_five (x : PairSpace ι κ → ℝ) {P : Poly (Marks ι κ)} (h : Alternating P) :
    (drift (pairEntry x) ^ 5) (pull P) = 0 := by
  rw [pull_drift_pow, mirror_pair]
  exact (congrArg pull (nil_sum (m := 2) (n := 2)
    (nil_sum (m := 1) (n := 1) (h.rank_one _ _) (h.rank_one _ _))
    (nil_sum (m := 1) (n := 1) (h.rank_one _ _) (h.rank_one _ _)))).trans (map_zero _)

def leftMark : Marks ι κ → ℝ
  | (.inl i,.inl j) => if i = j then 1 else 0
  | _ => 0

def rightMark : Marks ι κ → ℝ
  | (.inr i,.inr j) => if i = j then 1 else 0
  | _ => 0

omit [DecidableEq κ] in
theorem drift_left (P : Poly (Marks ι κ)) :
    drift leftMark P = ∑ i : ι, pderiv (.inl i, .inl i) P := by
  simp [drift_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, leftMark, ite_smul]

omit [DecidableEq ι] in
theorem drift_right (P : Poly (Marks ι κ)) :
    drift rightMark P = ∑ j : κ, pderiv (.inr j, .inr j) P := by
  simp [drift_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, rightMark, ite_smul]

omit [Fintype ι] [Fintype κ] in
theorem pull_second (i : ι) (j : κ) {P : Poly (Marks ι κ)} (h : Alternating P) :
    pderiv (i,j) (pderiv (i,j) (pull P)) =
      -(2:ℝ) • pull (pderiv (.inl i,.inl i) (pderiv (.inr j,.inr j) P)) := by
  rw [pull_pd, pull_pd, map_add (pderiv _), map_add (pderiv _), h.sq, h.sq,
    pderiv_comm ((.inr j,.inl i) : Marks ι κ), h, zero_add, add_zero, map_add, map_neg, neg_smul, two_smul]
  abel

theorem lap_pull {P : Poly (Marks ι κ)} (h : Alternating P) :
    lap (-1) (pull P) = (2:ℝ) • pull (drift leftMark (drift rightMark P)) := by
  have he (e : ι × κ) (Q : Poly (ι × κ)) :
      drift ((-1 : Matrix (ι × κ) (ι × κ) ℝ) e) Q = -pderiv e Q := by
    simp [drift_apply, Matrix.one_apply]
  simp only [lap_apply, he, Fintype.sum_prod_type, pull_second _ _ h,
    neg_smul, neg_neg, drift_left, drift_right, map_sum, smul_sum]
  rw [sum_comm]

theorem term_pull (j : ℕ) {P : Poly (Marks ι κ)} (h : Alternating P) :
    term (-1) j (pull P) =
      (j.factorial:ℝ)⁻¹ • pull ((drift leftMark ^ j) ((drift rightMark ^ j) P)) := by
  induction j generalizing P with
  | zero => simp
  | succ j ih =>
    rw [term_succ', lap_pull h, map_smul, ih ((h.drift _).drift _), smul_smul,
      smul_smul, pow_succ (drift leftMark), pow_succ (drift rightMark), mul_apply_eq_comp,
      mul_apply_eq_comp, ← mul_apply_eq_comp (drift rightMark ^ j) (drift leftMark),
      ((drift_comm rightMark leftMark).pow_left j).eq, mul_apply_eq_comp]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      show (2*((j:ℝ)+1))⁻¹ * 2 * (j.factorial:ℝ)⁻¹ =
        (((j:ℝ)+1) * j.factorial)⁻¹ by field_simp]

end GraphClustering.Cycle.Compute
end
