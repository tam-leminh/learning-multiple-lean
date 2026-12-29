module

public import CycleComputeDirections
public import CycleComputeFeatures
public import CycleBlocks

/-! Lemma 31. The reciprocal and numerator of the block trace generating series. Every coefficient is a polynomial in the original entries. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


def diagH (κ : Type) [DecidableEq κ] (H : Matrix ι ι ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks H 0 0 1

def core (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) (Poly (ι × κ)) :=
  (marked (diagH κ H)).map pull

def num (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) (n : ℕ) : Poly (ι × κ) :=
  PowerSeries.coeff n (numerator (core κ H))

def den (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) (n : ℕ) : Poly (ι × κ) :=
  PowerSeries.coeff n (reciprocal (core κ H))

theorem num_pull (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) (n : ℕ) :
    num κ H n = pull (PowerSeries.coeff n (numerator (marked (diagH κ H)))) :=
  (map_numerator _ _ _).symm

omit [DecidableEq ι] in
theorem core_deg (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ)
    (i j : ι ⊕ κ) : (core κ H i j).totalDegree ≤ 1 := by
  rw [core, Matrix.map_apply, marked_apply, map_sum]
  refine totalDegree_finsetSum_le fun a _ => ?_
  rw [map_mul, pull_X]
  have he (c : ℝ) : (pull (C c) : Poly (ι × κ)) = C c := by simp [pull]
  rw [he]
  refine (totalDegree_mul ..).trans ?_
  cases a <;> cases j <;> simp [mirror]

theorem num_deg (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) (n : ℕ) :
    (num κ H n).totalDegree ≤ n := numerator_deg _ (core_deg κ H) n

theorem den_deg (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) (n : ℕ) :
    (den κ H n).totalDegree ≤ n := reciprocal_deg _ (core_deg κ H) n

omit [DecidableEq ι] in
theorem marked_eval (H : Matrix ι ι ℝ) (y : Marks ι κ → ℝ) :
    (marked (diagH κ H)).map (eval y) =
      diagH κ H * Matrix.of (fun i j => y (i,j)) := by
  ext i j
  simp [marked_apply, Matrix.mul_apply]

omit [DecidableEq ι] in
theorem core_eval (H : Matrix ι ι ℝ) (y : ι × κ → ℝ) :
    (core κ H).map (eval y) = block H (noiseMatrix y) := by
  have hp : (core κ H).map (eval y) = (marked (diagH κ H)).map (eval (mirror y)) := by
    ext i j
    exact eval_pull y _
  have hm : Matrix.of (fun i j => mirror y (i,j)) =
      Matrix.fromBlocks 0 (noiseMatrix y) (noiseMatrix y)ᵀ 0 := by
    ext (i|i) (j|j) <;> rfl
  rw [hp, marked_eval, hm, diagH, Matrix.fromBlocks_multiply]
  simp [block]

theorem den_eval (H : Matrix ι ι ℝ) (y : ι × κ → ℝ) (n : ℕ) :
    eval y (den κ H n) = PowerSeries.coeff n (reciprocal (block H (noiseMatrix y))) := by
  rw [den, ← aeval_eq_eval, map_reciprocal, aeval_eq_eval, core_eval]

theorem core_trace (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) (k : ℕ)
    (hk : 0 < k) : trace ((core κ H)^(2*k)) = 2 * tracePolynomial κ H k := by
  apply poly_ext
  intro y
  rw [AddMonoidHom.map_trace, Matrix.map_pow, core_eval, trace_block _ _ _ hk, map_mul,
    map_ofNat]
  exact congrArg (fun c : ℝ => 2 * c) (eval_tracePolynomial H (noiseMatrix y) k).symm

theorem trace_num_den (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) (k : ℕ)
    (hk : 0 < k) :
    tracePolynomial κ H k = (-(2:ℝ)⁻¹) •
      ∑ j ∈ range (2*k+1), (j:ℝ) • (num κ H j * den κ H (2*k-j)) := by
  let : CharZero (Poly (ι × κ)) := ⟨fun _ _ h => Nat.cast_injective (R := ℝ) (by
    simpa using congrArg (eval (0 : ι × κ → ℝ)) h)⟩
  have hg := generating (core κ H) (2*k-1)
  rw [show 2*k-1+2 = 2*k+1 by omega, Nat.sub_add_cancel (show 1 ≤ 2*k by omega),
    core_trace _ _ _ hk] at hg
  simp only [num, den, smul_eq_C_mul, map_natCast, ← mul_assoc]
  rw [hg, map_neg, neg_mul_neg, ← mul_assoc, ← show C (2:ℝ) = (2:Poly (ι × κ)) by rw [map_ofNat],
    ← map_mul, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), map_one, one_mul]

/-- Two scalar shifts of the marked matrix for the numerator. -/
def shifted (H : Matrix ι ι ℝ) (y : ι × κ → ℝ) (u v : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  diagH κ H * Matrix.of (fun i j => (mirror y + u • leftMark + v • rightMark : Marks ι κ → ℝ) (i,j))

theorem W_num (H : Matrix ι ι ℝ) (y : ι × κ → ℝ) (n : ℕ) :
    W y (num κ H n) = ∑ j ∈ range (n+1), (j.factorial:ℝ)⁻¹ *
      ∑ z : Fin (n+1), (j.factorial * weights n j z) *
        ∑ t : Fin (n+1), (j.factorial * weights n j t) *
          PowerSeries.coeff n (numerator (shifted H y z.val t.val)) := by
  let L := diagH κ H
  have hp := num_deg κ H n
  rw [num_pull] at hp ⊢
  rw [W_pull (numerator_alt L n) y (numerator_deg (marked L) (marked_deg L) n) hp]
  simp only [← aeval_eq_eval, map_numerator, L]
  simp only [aeval_eq_eval, marked_eval, shifted]

end GraphClustering.Cycle.Compute
end
