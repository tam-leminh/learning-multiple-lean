module

public import LocalOverlapBase
public import Mathlib.Data.Fintype.CardEmbedding

/-! Count pairs of paths by the number of different vertices. A pair
using exactly r vertices is encoded by r vertex labels and two maps
from the path positions into those r labels. -/

@[expose] public section
noncomputable section
namespace GraphClustering.LocalLaw

open Finset

variable {j k n : ℕ}

abbrev PathPair (j k n : ℕ) := Placement j n × Placement k n

def vertexCount (p : PathPair j k n) : ℕ :=
  (pathVertices p.1 ∪ pathVertices p.2).card

theorem vertexCount_le (p : PathPair j k n) : vertexCount p ≤ j + k + 2 := by
  have hu := card_union_le (pathVertices p.1) (pathVertices p.2)
  simp only [pathVertices, card_image_of_injective _ p.1.injective,
    card_image_of_injective _ p.2.injective, card_univ, Fintype.card_fin] at hu
  unfold vertexCount pathVertices
  omega

private abbrev Code (j k n r : ℕ) :=
  (Fin r → Fin n) × (Fin (j+1) → Fin r) × (Fin (k+1) → Fin r)

theorem count_by_vertices (j k n r : ℕ) :
    (univ.filter fun p : PathPair j k n => vertexCount p = r).card ≤
      n ^ r * r ^ (j+k+2) := by
  let S := univ.filter fun p : PathPair j k n => vertexCount p = r
  have hcode (p : S) : ∃ c : Code j k n r,
      (∀ i, c.1 (c.2.1 i) = p.val.1 i) ∧ (∀ i, c.1 (c.2.2 i) = p.val.2 i) := by
    let V := pathVertices p.val.1 ∪ pathVertices p.val.2
    have hV : V.card = r := (mem_filter.mp p.property).2
    let e : V ≃ Fin r := Finset.equivFinOfCardEq hV
    let f (i) : V := ⟨p.val.1 i, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
    let g (i) : V := ⟨p.val.2 i, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩
    exact ⟨(fun a => (e.symm a).val, fun i => e (f i), fun i => e (g i)),
      fun i => congrArg Subtype.val (e.symm_apply_apply (f i)),
      fun i => congrArg Subtype.val (e.symm_apply_apply (g i))⟩
  choose c hc using hcode
  have hin : Function.Injective c := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      rw [← (hc p).1, ← (hc q).1, hpq]
    · apply Function.Embedding.ext
      intro i
      rw [← (hc p).2, ← (hc q).2, hpq]
  have h := Fintype.card_le_of_injective c hin
  rw [Fintype.card_coe] at h
  simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h
  rw [← pow_add, show j + 1 + (k + 1) = j+k+2 by omega] at h
  exact h

/-- Combine a per-pattern bound scaled by the number of vertices with
the encoding count. No independence between two paths is used. -/
theorem sum_by_vertices (F : PathPair j k n → ℝ) {M : ℝ} (hn : 0 < n)
    (hM : 0 ≤ M) (hF : ∀ p, (n : ℝ) ^ vertexCount p * F p ≤ M) :
    ∑ p, F p ≤ ((j+k+3 : ℕ) : ℝ) * ((j+k+2 : ℕ) : ℝ) ^ (j+k+2) * M := by
  let d := j+k+2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrange (p : PathPair j k n) (_ : p ∈ univ) : vertexCount p ∈ range (d+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (vertexCount_le p))
  rw [← sum_fiberwise_of_maps_to hrange]
  calc
    _ ≤ ∑ _r ∈ range (d+1), (d : ℝ)^d * M := by
      refine sum_le_sum fun r hr => ?_
      have hr' : r ≤ d := Nat.le_of_lt_succ (mem_range.mp hr)
      let S := univ.filter fun p : PathPair j k n => vertexCount p = r
      have hc : (S.card : ℝ) ≤ (n : ℝ)^r * (d : ℝ)^d := by
        exact_mod_cast (count_by_vertices j k n r).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr' _))
      calc
        _ ≤ ∑ _p ∈ S, M / (n : ℝ)^r := by
          refine sum_le_sum fun p hp => ?_
          have hu := hF p
          rw [(mem_filter.mp hp).2, mul_comm] at hu
          exact (le_div_iff₀ (by positivity)).mpr hu
        _ ≤ ((n : ℝ)^r * (d : ℝ)^d) * (M / (n : ℝ)^r) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by field_simp
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]

end GraphClustering.LocalLaw
end
