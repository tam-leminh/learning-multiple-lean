module

public import PathBasis
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Ordered products of raw matrices, including mixed candidates.
The single index type accommodates open forms and normalized traces. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Basis

open Finset Matrix

variable {n j D L : ℕ} {t₀ B : ℝ}

abbrev Word (j D L : ℕ) := Fin j → Index D L

def chain (M : Fin j → Mat n) : Mat n := (List.ofFn M).prod

theorem chain_const (A : Mat n) (j : ℕ) :
    chain (fun _ : Fin j => A) = A ^ j := by
  induction j with
  | zero => simp [chain]
  | succ j ih =>
    unfold chain at *
    rw [List.ofFn_succ, List.prod_cons, ih, pow_succ']

theorem chain_pair (A A' : Mat n) :
    chain ![A,A'] = A * A' := by
  simp [chain, List.ofFn_succ]

def term (d : Data n) (t₀ : ℝ) (r : Word j D L) : Mat n :=
  chain (fun i => factor d t₀ (r i))

def coeff (e : Fin j → Candidate) (t₀ : ℝ) (r : Word j D L) : ℝ :=
  ∏ i, scalar (e i) t₀ (r i)

theorem coeff_bound (ht : 0 < t₀) {e : Fin j → Candidate} (he : ∀ i, Bounded t₀ B (e i))
    (r : Word j D L) : |coeff e t₀ r| ≤ (max B (B ^ 2)) ^ j := by
  rw [coeff, abs_prod]
  exact (prod_le_prod₀ (s := univ) (fun _ _ => abs_nonneg _)
    (fun i _ => scalar_bound ht (he i) (r i))).trans_eq (by simp)

private theorem chain_step (M : Fin (j+1) → Mat n) :
    chain M = M 0 * chain (fun i : Fin j => M i.succ) := by
  simp only [chain, List.ofFn_succ, List.prod_cons]

theorem chain_expansion (d : Data n) (D L : ℕ) (e : Fin j → Candidate) (ht : 0 < t₀) :
    chain (fun i => raw d L (truncate D (e i))) =
      ∑ r : Word j D L, coeff e t₀ r • term d t₀ r := by
  induction j with
  | zero => simp [chain, coeff, term]
  | succ j ih =>
    let a := Fin.consEquiv (n := j) (fun _ => Index D L)
    rw [chain_step, ih (fun i => e i.succ), raw_expansion d D L (e 0) ht,
      ← Equiv.sum_comp a, Fintype.sum_prod_type (fun i => coeff e t₀ (a i) • term d t₀ (a i)),
      Finset.sum_mul]
    apply sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    change _ = coeff e t₀ (Fin.cons r s) • term d t₀ (Fin.cons r s)
    conv_rhs =>
      unfold coeff term
      rw [Fin.prod_univ_succ, chain_step]
    simp only [Fin.cons_zero, Fin.cons_succ, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (coeff _ _ _)]
    rfl

theorem linear_expansion (d : Data n) (D L : ℕ) (e : Fin j → Candidate) (ht : 0 < t₀)
    (F : Mat n →ₗ[ℝ] ℝ) :
    F (chain (fun i => raw d L (truncate D (e i)))) =
      ∑ r : Word j D L, coeff e t₀ r * F (term d t₀ r) := by
  rw [chain_expansion d D L e ht, map_sum]
  exact sum_congr rfl fun _ _ => map_smul F _ _

/-- Linear functional for the open walk statistic. -/
def openForm (x : Vec n) : Mat n →ₗ[ℝ] ℝ where
  toFun A := form A x
  map_add' A A' := by simp [form, Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by simp [form, Matrix.smul_mulVec, dotProduct_smul]

/-- Linear functional for the closed walk statistic. -/
def closedForm (n : ℕ) : Mat n →ₗ[ℝ] ℝ where
  toFun A := A.trace / n
  map_add' A A' := by simp [add_div]
  map_smul' c A := by simp [mul_div_assoc]

theorem open_expansion (d : Data n) (j D L : ℕ) (e : Candidate) (ht : 0 < t₀)
    (x : Vec n) :
    form ((raw d L (truncate D e))^j) x =
      ∑ r : Word j D L, coeff (fun _ => e) t₀ r * form (term d t₀ r) x := by
  have h := linear_expansion d D L (fun _ : Fin j => e) ht (openForm x)
  rw [chain_const] at h
  exact h

theorem trace_expansion (d : Data n) (j D L : ℕ) (e : Candidate) (ht : 0 < t₀) :
    ((raw d L (truncate D e))^j).trace / n =
      ∑ r : Word j D L, coeff (fun _ => e) t₀ r * ((term d t₀ r).trace / n) := by
  have h := linear_expansion d D L (fun _ : Fin j => e) ht (closedForm n)
  rw [chain_const] at h
  exact h

theorem mixed_expansion (d : Data n) (D L : ℕ) (e e' : Candidate) (ht : 0 < t₀) :
    innerTrace (raw d L (truncate D e)) (raw d L (truncate D e')) =
      ∑ r : Word 2 D L, coeff ![e,e'] t₀ r * ((term d t₀ r).trace / n) := by
  have h := linear_expansion d D L ![e,e'] ht (closedForm n)
  have hp : chain (fun i => raw d L (truncate D (![e,e'] i))) =
      raw d L (truncate D e) * raw d L (truncate D e') := by
    simp [chain, List.ofFn_succ]
  rw [hp] at h
  exact h

theorem word_card (j D L : ℕ) :
    Fintype.card (Word j D L) = ((D+1)*(D+1)*(L+1))^j := by
  simp only [Word, Index, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]

/-- Each factor introduces two degree indices and one length index. -/
theorem word_card_bound (j : ℕ) {K : ℝ} (hn : 0 < n)
    (hD : (D:ℝ) ≤ Real.log n) (hL : (L:ℝ) + 1 ≤ K * (1 + Real.log n)) :
    (Fintype.card (Word j D L):ℝ) ≤ K^j * (1 + Real.log n)^(3*j) := by
  rw [word_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_add, Nat.cast_one, pow_mul, ← mul_pow]
  have hd : (D:ℝ) + 1 ≤ 1 + Real.log n := by linarith
  have hl := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul (mul_self_le_mul_self (by positivity) hd) hL (by positivity)
    (by positivity)).trans_eq (by ring)

end GraphClustering.Path.Basis
end
