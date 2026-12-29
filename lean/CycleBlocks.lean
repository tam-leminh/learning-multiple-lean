module

public import CycleComputeQuad
public import CycleDAGTrace

/-! Two copies of the row and column variables in Lemma 31. The diagonal
blocks encode the ordered Gram entries symmetrically. The off-diagonal
blocks couple each row vector only to its matching column vector. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.Cycle.Compute

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def pairCopies {σ : Type} (A : Matrix σ σ ℝ) : Matrix (Bool × σ) (Bool × σ) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then A i.2 j.2 else 0

def pairCov (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) :
    Matrix (PairSpace ι κ) (PairSpace ι κ) ℝ :=
  pairCopies (Matrix.fromBlocks H 0 0 (1 : Matrix κ κ ℝ))

def pairSubQ (Y : Matrix ι κ ℝ) (v : Feature → ℝ) (a b : Bool) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    Matrix.fromBlocks
      ((v (some (false,a,b)) + v (some (false,b,a))) • (1 : Matrix ι ι ℝ))
      (if a = b then v none • Y else 0)
      (if a = b then v none • Yᵀ else 0)
      ((v (some (true,a,b)) + v (some (true,b,a))) • (1 : Matrix κ κ ℝ))

def pairQ (Y : Matrix ι κ ℝ) (v : Feature → ℝ) :
    Matrix (PairSpace ι κ) (PairSpace ι κ) ℝ :=
  Matrix.of fun i j => pairSubQ Y v i.1 j.1 i.2 j.2

omit [Fintype ι] [DecidableEq ι] in
theorem pairCov_symm (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ)
    (hH : H.IsSymm) : (pairCov κ H).IsSymm := by
  apply Matrix.IsSymm.ext
  rintro ⟨a,i|i⟩ ⟨b,j|j⟩ <;> simp [pairCov,pairCopies,Matrix.one_apply,eq_comm]
  split <;> first | rfl | exact hH.apply j i

omit [Fintype ι] [Fintype κ] in
theorem pairQ_symm (Y : Matrix ι κ ℝ) (v : Feature → ℝ) : (pairQ Y v).IsSymm := by
  apply Matrix.IsSymm.ext
  rintro ⟨a,i|i⟩ ⟨b,j|j⟩ <;> simp [pairQ, pairSubQ, Matrix.one_apply, eq_comm, add_comm]
  all_goals split <;> simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem featureSq_eq (Y : Matrix ι κ ℝ) (x : PairSpace ι κ → ℝ) :
    featureSq (features Y x) = pairEntry x ⬝ᵥ pairEntry x := by
  simp only [featureSq, dotProduct, Fintype.sum_prod_type, pairEntry, Fintype.sum_bool,
    features, sum_mul, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private theorem pairCopies_mul {σ : Type} [Fintype σ] (A B : Matrix σ σ ℝ) :
    pairCopies A * pairCopies B = pairCopies (A * B) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> simp [pairCopies, Matrix.mul_apply, Fintype.sum_prod_type]

private theorem pairCopies_pow {σ : Type} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℝ) (k : ℕ) :
    pairCopies A ^ k = pairCopies (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [pairCopies, Matrix.one_apply, Prod.mk.injEq, ite_and]
  | succ k ih => rw [pow_succ, ih, pairCopies_mul, pow_succ]

private theorem trace_pairCopies {σ : Type} [Fintype σ] (A : Matrix σ σ ℝ) :
    (pairCopies A).trace = 2 * A.trace := by
  simp [Matrix.trace, pairCopies, Fintype.sum_prod_type, two_mul]

omit [Fintype ι] [Fintype κ] in
private theorem pairQ_single (Y : Matrix ι κ ℝ) :
    pairQ Y (Pi.single none 1) = pairCopies (Matrix.fromBlocks 0 Y Yᵀ 0) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> cases i <;> cases j <;> simp [pairQ, pairSubQ, pairCopies, h]

theorem trace_pair (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (k : ℕ) :
    trace ((pairCov κ H * pairQ Y (Pi.single none 1)) ^ k) =
      2 * trace ((block H Y) ^ k) := by
  rw [pairCov,pairQ_single,pairCopies_mul,pairCopies_pow,trace_pairCopies,Matrix.fromBlocks_multiply]
  simp [block]

private theorem trace_swap (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ)
    (k : ℕ) (hk : 0 < k) : trace ((B*A)^k) = trace ((A*B)^k) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_pow_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, pow_succ']

theorem trace_block (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) (k : ℕ) (hk : 0 < k) :
    trace ((block H Y) ^ (2*k)) = 2 * trace ((H * Y * Yᵀ)^k) := by
  rw [block, pow_mul, sq, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.fromBlocks_diagonal_pow, Matrix.trace_fromBlocks]
  rw [trace_swap (H*Y) Yᵀ k hk, two_mul]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem split_product (x : ι ⊕ κ → ℝ) (y : ι → ℝ) (z : κ → ℝ) :
    x ⬝ᵥ (Sum.elim y z) = x ∘ Sum.inl ⬝ᵥ y + x ∘ Sum.inr ⬝ᵥ z := by
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]

private def row {σ : Type} (x : Bool × σ → ℝ) (a : Bool) (i : σ) := x (a,i)

private theorem blocks_sum (Y : Matrix ι κ ℝ) (v : Feature → ℝ) (x : PairSpace ι κ → ℝ) :
    x ⬝ᵥ (pairQ Y v *ᵥ x) =
      ∑ a, ∑ b, row x a ⬝ᵥ (pairSubQ Y v a b *ᵥ row x b) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, pairQ, Matrix.of_apply, row]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum]
  rw [sum_comm]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem cross_transpose (Y : Matrix ι κ ℝ) (r : ι → ℝ) (s : κ → ℝ) :
    s ⬝ᵥ (Yᵀ *ᵥ r) = r ⬝ᵥ (Y *ᵥ s) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]

private def cross (Y : Matrix ι κ ℝ) (x : PairSpace ι κ → ℝ) (a : Bool) :=
  (row x a ∘ Sum.inl) ⬝ᵥ (Y *ᵥ row x a ∘ Sum.inr)

private theorem pairSubQ_form (Y : Matrix ι κ ℝ) (v : Feature → ℝ) (x : PairSpace ι κ → ℝ)
    (a b : Bool) :
    row x a ⬝ᵥ (pairSubQ Y v a b *ᵥ row x b) =
      (v (some (false,a,b)) + v (some (false,b,a))) * features Y x (some (false,a,b)) +
      (v (some (true,a,b)) + v (some (true,b,a))) * features Y x (some (true,a,b)) +
      (if a = b then 2 * v none * cross Y x a else 0) := by
  have hf : features Y x (some (false,a,b)) =
      (row x a ∘ Sum.inl) ⬝ᵥ (row x b ∘ Sum.inl) := rfl
  have ht : features Y x (some (true,a,b)) =
      (row x a ∘ Sum.inr) ⬝ᵥ (row x b ∘ Sum.inr) := rfl
  rw [hf,ht,pairSubQ, Matrix.fromBlocks_mulVec, split_product,dotProduct_add,dotProduct_add]
  by_cases hab : a = b
  · subst b
    simp only [↓reduceIte, Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,
      smul_eq_mul,cross_transpose,cross]
    ring
  · simp only [hab,↓reduceIte, Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,
      smul_eq_mul,Matrix.zero_mulVec,dotProduct_zero,zero_add,add_zero]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem features_cross (Y : Matrix ι κ ℝ) (x : PairSpace ι κ → ℝ) :
    features Y x none = ∑ a, cross Y x a := by
  simp only [features, dotProduct, Fintype.sum_prod_type, pairEntry, Fintype.sum_bool,
    cross, row, Matrix.mulVec, Function.comp_apply, mul_sum, add_mul, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [DecidableEq ι] [DecidableEq κ] in
private theorem features_symm (Y : Matrix ι κ ℝ) (x : PairSpace ι κ → ℝ) (b : Bool) :
    features Y x (some (b,false,true)) = features Y x (some (b,true,false)) := by
  cases b <;> simp only [features] <;> exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem quad_pairQ (Y : Matrix ι κ ℝ) (v : Feature → ℝ) (x : PairSpace ι κ → ℝ) :
    quad (pairQ Y v) x = v ⬝ᵥ features Y x := by
  rw [quad, blocks_sum]
  simp only [pairSubQ_form]
  simp only [dotProduct, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    features_symm, features_cross]
  ring

variable {X : Type} {S : Set (X → ℝ)} {b : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem fits_pairCov (κ : Type) [Fintype κ] [DecidableEq κ]
    (H : X → Matrix ι ι ℝ) (h : ∀ i j, Fits S b (fun x => H x i j))
    (i j : PairSpace ι κ) :
    Fits S (b+1) (fun x => pairCov κ (H x) i j) := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨c,j⟩
  by_cases hac : a = c
  · subst c
    cases i <;> cases j <;> simp only [pairCov, pairCopies, Matrix.of_apply, ↓reduceIte,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    · exact (h _ _).mono (Nat.le_succ _)
    all_goals exact (Fits.const S _).mono (Nat.zero_le _)
  · simp only [pairCov, pairCopies, Matrix.of_apply, hac, ↓reduceIte]
    exact (Fits.const S _).mono (Nat.zero_le _)

omit [Fintype ι] [Fintype κ] in
theorem fits_pairQ (Y : X → Matrix ι κ ℝ) (v : Feature → ℝ)
    (h : ∀ i j, Fits S b (fun x => Y x i j)) (i j : PairSpace ι κ) :
    Fits S (b+1) (fun x => pairQ (Y x) v i j) := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨c,j⟩
  have hw (i : ι) (j : κ) : Fits S (b+1) (fun x => v none * Y x i j) :=
    ((Fits.const S (v none)).mul (h i j)).mono (by omega)
  by_cases hac : a = c <;> cases i <;> cases j <;> simp only [pairQ, pairSubQ,
    Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, hac, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  all_goals first | exact hw _ _ | exact (Fits.const S _).mono (Nat.zero_le _)

end GraphClustering.Cycle.Compute
end
