module

public import CycleComputeContraction

/-! Lemma 31. Collapse all reciprocal Wick corrections of each order to a polynomial number of quadratic Gaussian moments. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute



def featureW : ℕ → (Feature → ℝ) → ℝ
  | 0, _ => 1
  | 1, f => f none
  | k+2, f => ((k:ℝ)+2)⁻¹ * (f none * featureW (k+1) f - featureSq f * featureW k f)

theorem featureSq_ridge {k : ℕ} {F : (Feature → ℝ) → ℝ} (h : F ∈ Ridge k) :
    (fun x => featureSq x * F x) ∈ Ridge (k+2) := by
  have he : (fun x => featureSq x * F x) =
      ∑ a : Bool, ∑ b : Bool, (fun x => x (some (false,a,b)) * (x (some (true,a,b)) * F x)) := by
    ext x
    simp only [featureSq, sum_mul, Finset.sum_apply, mul_assoc]
  rw [he]
  exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    ridge_succ (ridge_succ h _) _

theorem featureW_ridge (k : ℕ) : featureW k ∈ Ridge k := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [show featureW 0 = (fun _ => 1) by ext x; simp [featureW]] using
      (ridge_lin 0 (0 : Feature → ℝ))
  | one =>
    have hz : featureW 0 ∈ Ridge 0 := by
      simpa [show featureW 0 = (fun _ => 1) by ext x; simp [featureW]] using
        (ridge_lin 0 (0 : Feature → ℝ))
    simpa [featureW] using ridge_succ hz none
  | more k hk hk' =>
    exact Submodule.smul_mem _ ((k:ℝ)+2)⁻¹
      (Submodule.sub_mem _ (ridge_succ hk' none) (featureSq_ridge hk))

theorem featureW_eq {σ : Type} [Fintype σ] [DecidableEq σ]
    (a y : σ → ℝ) (f : Feature → ℝ) (hf : f none = a ⬝ᵥ y) (hg : featureSq f = a ⬝ᵥ a) (k : ℕ) :
    W y (ep (linForm a) k) = featureW k f := by
  induction k using Nat.twoStepInduction with
  | zero => simp [W, featureW]
  | one =>
    have hh := expo_step a y 1 0
    simpa [featureW, hf, W, drift_one] using hh
  | more k hk hk' =>
    have hh := expo_step a y 1 (k+1)
    rw [drift_ep, drift_one, zero_mul, zero_add, map_smul, smul_eq_mul,
      one_mul, one_mul, one_mul, hk, hk', Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] at hh
    rw [featureW, hf, hg, ← hh, inv_mul_cancel_left₀ (by positivity)]

end GraphClustering.Cycle.Compute
end
