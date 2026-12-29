module

public import CycleComputeMarked

/-! Lemma 31. The reciprocal Wick factor and all finite cross contractions for symmetric H, including singular and indefinite H. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem noiseMatrix_entry (y : ι × κ → ℝ) : (fun e : ι × κ => noiseMatrix y e.1 e.2) = y := rfl

theorem den_expansion (H : Matrix ι ι ℝ) (hH : H.IsSymm) (κ : Type)
    [Fintype κ] [DecidableEq κ] (n : ℕ) :
    ∃ w : (PairSpace ι κ → Fin (2*n+1)) → ℝ,
      den κ H n = ∑ z, w z • ep (linForm (pairEntry (node z))) n ∧
      ∀ Q : Matrix (PairSpace ι κ) (PairSpace ι κ) ℝ,
        mg (pairCov κ H) Q n =
          ∑ z, w z * ((n.factorial:ℝ)⁻¹ * quad Q (node z)^n) := by
  obtain ⟨w,hw⟩ := mg_grid (pairCov κ H) n
  refine ⟨w, ?_, fun Q => hw Q n le_rfl⟩
  apply poly_ext
  intro y
  rw [den_eval, ← mg_reciprocal _ (pairCov_symm κ H hH) _
    (pairQ_symm (noiseMatrix y) (Pi.single none 1)) _ (trace_pair H (noiseMatrix y)),
    hw _ n le_rfl]
  simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, quad_pairQ, single_dotProduct,
    one_mul, ep, map_pow, linForm_eval]
  rfl

theorem W_product (H : Matrix ι ι ℝ) (hH : H.IsSymm) (y : ι × κ → ℝ) (n m : ℕ) :
    W y (num κ H n * den κ H m) =
      ∑ j ∈ range 5, contraction y (num κ H n) j (den κ H m) := by
  obtain ⟨w,hw,_⟩ := den_expansion H hH κ m
  rw [num_pull]
  exact W_product_sum _ _ _ (fun z => pairEntry (node z)) w m 5 hw
    (fun z => drift_five _ (numerator_alt _ _))

theorem W_den (H : Matrix ι ι ℝ) (hH : H.IsSymm) (y : ι × κ → ℝ) (n : ℕ)
    (c : (Feature → Fin (n+1)) → ℝ)
    (hc : ∀ f : Feature → ℝ, featureW n f = ∑ z, c z * (node z ⬝ᵥ f)^n) :
    W y (den κ H n) = ∑ z, (c z * n.factorial) *
      mg (pairCov κ H) (pairQ (noiseMatrix y) (node z)) n := by
  obtain ⟨w,hden,hw⟩ := den_expansion H hH κ n
  rw [hden]
  simp only [map_sum, map_smul, smul_eq_mul, hw, mul_sum]
  rw [sum_comm (s := (univ : Finset (Feature → Fin (n+1))))]
  refine sum_congr rfl fun t _ => ?_
  rw [featureW_eq _ y (features (noiseMatrix y) (node t)) rfl
    (featureSq_eq _ _), hc, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [quad_pairQ]
  field_simp

theorem W_trace (H : Matrix ι ι ℝ) (hH : H.IsSymm) (y : ι × κ → ℝ)
    (k : ℕ) (hk : 0 < k) :
    W y (tracePolynomial κ H k) =
      -(2:ℝ)⁻¹ * ∑ j ∈ range (2*k+1), (j:ℝ) *
        ∑ l ∈ range 5, contraction y (num κ H j) l (den κ H (2*k-j)) := by
  rw [trace_num_den κ H k hk]
  simp only [map_smul, smul_eq_mul, map_sum, W_product H hH]

end GraphClustering.Cycle.Compute
end
