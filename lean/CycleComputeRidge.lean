module

public import CycleComputeInterp

/-! Lemma 31. Homogeneous polynomials in a fixed number of variables as short combinations of powers of linear forms. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type} [Fintype σ]


def linForm (a : σ → ℝ) : Poly σ := ∑ i, C (a i) * X i

theorem linForm_deg (a : σ → ℝ) : (linForm a).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans ?_
  simp

theorem linForm_eval (a x : σ → ℝ) : eval x (linForm a) = a ⬝ᵥ x := by
  simp [linForm, dotProduct]

theorem linForm_pd (a : σ → ℝ) (i : σ) : pderiv i (linForm a) = C (a i) := by
  simp [linForm, Pi.single_apply]

variable [DecidableEq σ]

def Ridge (k : ℕ) : Submodule ℝ ((σ → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun z : σ → Fin (k+1) => fun x => (node z ⬝ᵥ x)^k)

theorem ridge_lin (k : ℕ) (a : σ → ℝ) :
    (fun x => (a ⬝ᵥ x)^k) ∈ Ridge k := by
  let b (z : σ → Fin (k+1)) := eval a (∏ i, basisAt i (z i))
  have he : (fun x => (a ⬝ᵥ x)^k) =
      ∑ z : σ → Fin (k+1), b z • (fun x => (node z ⬝ᵥ x)^k) := by
    ext x
    have hdeg := (totalDegree_pow (linForm x) k).trans
      ((Nat.mul_le_mul_left k (linForm_deg x)).trans (mul_one k).le)
    have hv := congrArg (eval a) (interp_poly _ hdeg)
    simp only [map_pow, linForm_eval, map_sum, map_mul, eval_C, dotProduct_comm x] at hv
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hv.trans (sum_congr rfl fun z _ => mul_comm ..)
  rw [he]
  exact Submodule.sum_mem _ fun z _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self z))

theorem ridge_decomp {k : ℕ} {f : (σ → ℝ) → ℝ} (h : f ∈ Ridge k) :
    ∃ w : (σ → Fin (k+1)) → ℝ, ∀ x, f x = ∑ z, w z * (node z ⬝ᵥ x)^k := by
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  exact ⟨w, fun x => by simpa [Finset.sum_apply] using congrFun hw.symm x⟩

theorem ridge_pow_succ (k : ℕ) (a : σ → ℝ) (i : σ) :
    (fun x => x i * (a ⬝ᵥ x)^k) ∈ Ridge (k+1) := by
  have he : (fun x => x i * (a ⬝ᵥ x)^k) =
      ((k:ℝ)+1)⁻¹ • ∑ z : Fin (k+1+1), weights (k+1) 1 z •
        (fun x => (bump a i z.val ⬝ᵥ x)^(k+1)) := by
    ext x
    have hdeg := (totalDegree_pow (linForm x) (k+1)).trans
      ((Nat.mul_le_mul_left (k+1) (linForm_deg x)).trans (mul_one (k+1)).le)
    have hv := eval_pd 1 a i _ hdeg
    simp only [Function.iterate_one, pderiv_pow, linForm_pd, Nat.add_sub_cancel, map_mul,
      map_pow, map_add, map_one, map_natCast, linForm_eval, eval_C, dotProduct_comm x, Nat.factorial_one,
      Nat.cast_one, one_mul, Nat.cast_add] at hv
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hv]
    field_simp
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z _ =>
    Submodule.smul_mem _ _ (ridge_lin _ _))

theorem ridge_succ {k : ℕ} {f : (σ → ℝ) → ℝ} (h : f ∈ Ridge k) (i : σ) :
    (fun x => x i * f x) ∈ Ridge (k+1) := by
  obtain ⟨w,hw⟩ := ridge_decomp h
  have he : (fun x => x i * f x) =
      ∑ z, w z • (fun x => x i * (node z ⬝ᵥ x)^k) := by
    ext x
    simp only [hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [he]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (ridge_pow_succ _ _ _)

end GraphClustering.Cycle.Compute
end
