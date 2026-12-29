module

public import PathMainTerm
public import Mathlib.Data.Fintype.CardEmbedding

/-! The main path contribution after replacing the endpoint degrees by
one plus the external Poisson degrees. Compute the underlying finite sum
over all type labels and all injective placements. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree
namespace GraphClustering.Path

variable {ℓ n j : ℕ} {η : Param ℓ} {δ R H B : ℝ} {e f : Candidate}

/-- The unscaled path weight including the probabilities of the type labels.
The n denominators are restored when summing over placements. -/
def labelPathWeight (η : Param ℓ) (j : ℕ) (x : Fin (j+2) → Fin ℓ) : ℝ :=
  (∏ a, η.1 (x a)) *
    ∏ i : Fin (j+1), η.2 (x i.castSucc) * η.2 (x i.succ) / mean η

def endpointPoisson (η : Param ℓ) (e f : Candidate) (i : Fin ℓ) : ℝ :=
  ∑' k, phi (η.2 i) k * (e.h (k+1) * f.h (k+1))

def labelMainTerm (η : Param ℓ) (e f : Candidate) (j : ℕ) (x : Fin (j+2) → Fin ℓ) : ℝ :=
  labelPathWeight η j x * endpointPoisson η e f (x 0) *
    endpointPoisson η e f (x (Fin.last (j+1))) * (e.t * f.t)^(j+1)

private theorem labelPathWeight_split (η : Param ℓ) (j : ℕ) (x : Fin (j+2) → Fin ℓ) :
    labelPathWeight η j x =
      (η.1 (x 0) * η.2 (x 0)) *
      (η.1 (x (Fin.last (j+1))) * η.2 (x (Fin.last (j+1))) / mean η) *
      ∏ i : Fin j, (η.1 (x i.castSucc.succ) * η.2 (x i.castSucc.succ)^2 / mean η) := by
  unfold labelPathWeight
  rw [prod_div_distrib, prod_mul_distrib, Fin.prod_univ_succ (fun a => η.1 (x a)),
    Fin.prod_univ_castSucc (fun a : Fin (j+1) => η.1 (x a.succ)),
    Fin.prod_univ_succ (fun a : Fin (j+1) => η.2 (x a.castSucc)),
    Fin.prod_univ_castSucc (fun a : Fin (j+1) => η.2 (x a.succ))]
  simp only [prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, sq, pow_succ (mean η)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem labelPathWeight_average [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (j : ℕ) (F : Fin ℓ → ℝ) :
    (∑ x : Fin (j+2) → Fin ℓ, labelPathWeight η j x * F (x 0) * F (x (Fin.last (j+1)))) =
      mean η * cg η ^ j * (∑ i, η.1 i * (η.2 i / mean η) * F i)^2 := by
  let T (i : Fin ℓ) := η.1 i * (η.2 i / mean η) * F i
  let U (i : Fin ℓ) := η.1 i * η.2 i^2 / mean η
  have hU : cg η ^ j = ∑ u : Fin j → Fin ℓ, ∏ i, U (u i) := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin j => Fin ℓ) (fun _ => U)]
    simp [U, cg, ← sum_div, div_pow]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+2) => Fin ℓ)),
    Fintype.sum_prod_type]
  have hrewrite :
      mean η * cg η ^ j * (∑ i, T i)^2 =
        ∑ a, ∑ b, ∑ u : Fin j → Fin ℓ, mean η * T a * T b * ∏ i, U (u i) := by
    rw [hU]
    simp only [← mul_sum, ← sum_mul]
    ring
  rw [hrewrite]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (j+1) => Fin ℓ)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => ?_
  rw [labelPathWeight_split]
  simp only [Fin.consEquiv_apply, Fin.snocEquiv_apply, Fin.cons_zero, Fin.cons_succ,
    ← Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, T, U]
  have hD := mean_pos hδ hη
  field_simp

variable [NeZero ℓ]

theorem labelMainTerm_sum (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (j : ℕ) :
    (∑ x : Fin (j+2) → Fin ℓ, labelMainTerm η e f j x) = pathTerm η e f j := by
  have hF (k : ℕ) : |e.h k * f.h k| ≤ H^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (he.h_le k) (hf.h_le k) (abs_nonneg _) ((abs_nonneg _).trans (he.h_le k))
  have hu : (∑ i, η.1 i * (η.2 i / mean η) * endpointPoisson η e f i) = endpointTerm η e f :=
    endpoint_size_bias hδ hη (F := fun k => e.h k * f.h k) hF
  unfold labelMainTerm
  rw [← sum_mul, labelPathWeight_average hδ hη j, hu, pathTerm]
  ring

/-- Averaging the main terms over all types and all simple path placements
gives the profile's length contribution times the exact injection factor. -/
theorem embedded_main_term_sum (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (n j : ℕ) :
    (∑ _p : Fin (j+2) ↪ Fin n, (∑ x : Fin (j+2) → Fin ℓ,
      labelMainTerm η e f j x) / (n:ℝ)^(j+1)) / n =
        embeddingFraction n (j+2) * pathTerm η e f j := by
  rw [labelMainTerm_sum hδ hη he hf, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, embeddingFraction,
    pow_succ (n:ℝ) (j+1)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end GraphClustering.Path
end
