module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
open Matrix
namespace GraphClustering.Path
noncomputable section

variable {n j : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- The graph and the common auxiliary draws after conditioning. In the model
A is a loopless adjacency matrix. The deterministic identities need symmetry only. -/
structure Data (n : ℕ) where
  A : Mat n
  symm : A.IsSymm
  D : ℝ
  aux : Vec n

structure Candidate where
  g : ℕ → ℝ
  h : ℕ → ℝ
  t : ℝ

def degree (d : Data n) (v : Fin n) : ℕ := (Finset.univ.filter fun w => d.A v w = 1).card

/-- The signed loading vector of Lemma 18. -/
def signal (z b : Vec n) : Vec n := fun v => z v * Real.sqrt (b v / n)

/-- Every candidate uses the same auxiliary propensity at each vertex, even
on terms corresponding to absent edges. -/
def centered (d : Data n) : Mat n := Matrix.of fun v w =>
  d.A v w - d.D * d.aux v * d.aux w / n

theorem centered_symm (d : Data n) : (centered d).IsSymm := by
  ext v w
  simp only [centered, Matrix.transpose_apply, Matrix.of_apply, d.symm.apply v w]
  ring

def product (W : Mat n) (p : Fin (j+1) → Fin n) : ℝ :=
  ∏ i : Fin j, W (p i.castSucc) (p i.succ)

theorem product_reverse {W : Mat n} (h : W.IsSymm) (p : Fin (j+1) → Fin n) :
    product W (p ∘ Fin.rev) = product W p := by
  unfold product
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.revPerm_apply]
  exact h.apply _ _

/-- The coefficient of t^j in (36) for j positive. -/
def coefficient (W : Mat n) (j : ℕ) (v w : Fin n) : ℝ := by
  classical
  exact ∑ p : Fin (j+1) → Fin n,
    if Function.Injective p ∧ p 0 = v ∧ p (Fin.last j) = w then product W p else 0

theorem coefficient_symm {W : Mat n} (h : W.IsSymm) (j : ℕ) (v w : Fin n) :
    coefficient W j w v = coefficient W j v w := by
  classical
  unfold coefficient
  apply Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl (Fin n)))
  intro p
  have hinj : Function.Injective (p ∘ Fin.rev) ↔ Function.Injective p := by
    refine ⟨fun hp i k hik => ?_, fun hp => hp.comp Fin.rev_injective⟩
    have heq := @hp i.rev k.rev (by simpa using hik)
    exact Fin.rev_injective heq
  change (if _ then _ else _) =
    if Function.Injective (p ∘ Fin.rev) ∧ (p ∘ Fin.rev) 0 = v ∧
      (p ∘ Fin.rev) (Fin.last j) = w then product W (p ∘ Fin.rev) else 0
  simp only [product_reverse h, hinj, Function.comp_apply, Fin.rev_zero, Fin.rev_last,
    and_comm (a := p (Fin.last j) = v)]

theorem coefficient_diag (W : Mat n) (j : ℕ) (v : Fin n) :
    coefficient W (j+1) v v = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p _
  apply ite_eq_right
  rintro ⟨hp, h0, h1⟩
  have he := congrArg Fin.val (hp (h0.trans h1.symm))
  simp at he

def paths (d : Data n) (L : ℕ) (t : ℝ) : Mat n := Matrix.of fun v w =>
  ∑ j ∈ Finset.range L, t ^ (j+1) * coefficient (centered d) (j+1) v w

@[simp] theorem paths_diag (d : Data n) (L : ℕ) (t : ℝ) (v : Fin n) :
    paths d L t v v = 0 := by simp [paths, coefficient_diag]

theorem paths_symm (d : Data n) (L : ℕ) (t : ℝ) : (paths d L t).IsSymm := by
  ext v w
  simp only [Matrix.transpose_apply, paths, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (coefficient_symm (centered_symm d) _ v w)

/-- The raw matrix K in (37). -/
def raw (d : Data n) (L : ℕ) (e : Candidate) : Mat n :=
  diagonal (e.g ∘ degree d) + diagonal (e.h ∘ degree d) *
    paths d L e.t * diagonal (e.h ∘ degree d)

theorem raw_entry (d : Data n) (L : ℕ) (e : Candidate) (v w : Fin n) :
    raw d L e v w = (if v = w then e.g (degree d v) else 0) +
      e.h (degree d v) * paths d L e.t v w * e.h (degree d w) := by
  simp [raw, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]

@[simp] theorem raw_diag (d : Data n) (L : ℕ) (e : Candidate) (v : Fin n) :
    raw d L e v v = e.g (degree d v) := by simp [raw_entry]

theorem raw_symm (d : Data n) (L : ℕ) (e : Candidate) : (raw d L e).IsSymm := by
  ext v w
  by_cases hv : v = w
  · subst v
    rfl
  simp only [Matrix.transpose_apply, raw_entry, ite_eq_right hv, ite_eq_right (Ne.symm hv),
    (paths_symm d L e.t).apply v w]
  ring

def Z (K : Mat n) : ℝ := (K ^ 2).trace / n
def normalized (K : Mat n) : Mat n := (Real.sqrt (Z K))⁻¹ • K
def innerTrace (K K' : Mat n) : ℝ := (K * K').trace / n
def form (K : Mat n) (x : Vec n) : ℝ := x ⬝ᵥ K *ᵥ x
def length (x : Vec n) : ℝ := Real.sqrt (x ⬝ᵥ x)

theorem innerTrace_self (K : Mat n) : innerTrace K K = Z K := by
  simp [innerTrace, Z, pow_two]

theorem normalized_symm {K : Mat n} (h : K.IsSymm) : (normalized K).IsSymm :=
  h.smul _

theorem trace_sq (K : Mat n) (h : K.IsSymm) :
    (K ^ 2).trace = ∑ v, ∑ w, K v w ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, pow_two, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [h.apply v w]

theorem Z_nonneg {K : Mat n} (h : K.IsSymm) : 0 ≤ Z K := by
  rw [Z, trace_sq K h]
  exact div_nonneg (Finset.sum_nonneg fun v _ =>
    Finset.sum_nonneg fun w _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem normalized_trace {K : Mat n} (hz : 0 < Z K) :
    ((normalized K) ^ 2).trace = (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by
    intro he
    simp [Z, he] at hz
  rw [normalized, smul_pow, Matrix.trace_smul, smul_eq_mul, inv_pow, Real.sq_sqrt hz.le]
  apply mul_left_cancel₀ hz.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul, Z]
  field_simp

theorem normalized_form (K : Mat n) (x : Vec n) :
    form (normalized K) x = form K x / Real.sqrt (Z K) := by
  rw [form, normalized, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, form, div_eq_mul_inv,
    mul_comm]

theorem normalized_innerTrace (K K' : Mat n) :
    innerTrace (normalized K) (normalized K') =
      innerTrace K K' / (Real.sqrt (Z K) * Real.sqrt (Z K')) := by
  rw [normalized, normalized, innerTrace, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, innerTrace, smul_eq_mul, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem normalized_trace_pow (K : Mat n) (a : ℕ) :
    ((normalized K) ^ a).trace / n = ((K ^ a).trace / n) / Real.sqrt (Z K) ^ a := by
  rw [normalized, smul_pow, Matrix.trace_smul, smul_eq_mul, inv_pow, div_eq_mul_inv]
  simp only [div_eq_mul_inv]
  ring

theorem normalized_length (K : Mat n) (x : Vec n) (a : ℕ) :
    length ((normalized K) ^ a *ᵥ x) = length (K ^ a *ᵥ x) / Real.sqrt (Z K) ^ a := by
  rw [normalized, smul_pow, Matrix.smul_mulVec, length, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity), length, inv_pow]
  rw [div_eq_mul_inv, mul_comm]

theorem length_sq {K : Mat n} (h : K.IsSymm) (x : Vec n) :
    length (K *ᵥ x) ^ 2 = form (K ^ 2) x := by
  have he : x ᵥ* K = K *ᵥ x := by
    ext v
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun w _ => by rw [h.apply v w, mul_comm]
  have hn : 0 ≤ (K *ᵥ x) ⬝ᵥ (K *ᵥ x) :=
    Finset.sum_nonneg fun v _ => mul_self_nonneg _
  rw [length, Real.sq_sqrt hn, form, pow_two, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x K (K *ᵥ x), he]

end
end GraphClustering.Path

