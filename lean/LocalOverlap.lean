module

public import LocalOverlapPaths
public import LocalOverlapCount
public import LocalMarginalProduct

/-!
Summing present-edge probabilities for two fixed simple paths in the
finite graph law. Distinct paths with common endpoints lose an extra
power of n compared with pairs sharing just one vertex.
-/

@[expose] public section
noncomputable section
namespace GraphClustering.LocalLaw
open Degree Finset

variable {ℓ j k n : ℕ} {η : Param ℓ} {δ R τ : ℝ}

private theorem rank_weight {C z : ℝ} {r e d u : ℕ} (hz : 1 ≤ z)
    (hc : 0 ≤ C) (hcz : C ≤ z) (hr : r ≤ e + u) (hd : e ≤ d) :
    z^r * (C / z)^e ≤ (1 + C)^d * z^u := by
  have hp := zero_lt_one.trans_le hz
  have h₁ : r - u ≤ e := by omega
  have h₂ : r ≤ (r-u) + u := by omega
  calc
    _ ≤ z^(r-u+u) * (C / z)^(r-u) := by
      exact mul_le_mul (pow_le_pow_right₀ hz h₂)
        (pow_le_pow_of_le_one (by positivity) ((div_le_one hp).mpr hcz) h₁)
        (by positivity) (by positivity)
    _ = C^(r-u) * z^u := by rw [pow_add, div_pow]; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ hc (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right hc) (h₁.trans hd))

private theorem controlled_sum (P : Placement j n → Placement k n → Prop)
    [∀ f g, Decidable (P f g)] (u : ℕ)
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hN : 2 * R ^ 2 / δ ≤ n)
    (hr : ∀ f g, P f g → (pathVertices f ∪ pathVertices g).card ≤
      (edges (line j) f ∪ edges (line k) g).card + u) :
    (∑ f : Placement j n, ∑ g : Placement k n,
      if P f g then graphAvg η τ (fun a =>
        if ∀ e ∈ edges (line j) f ∪ edges (line k) g, a e = true then 1 else 0)
      else 0) ≤ overlapConst j k (2 * R ^ 2 / δ) * (n : ℝ)^u := by
  rw [← Fintype.sum_prod_type', overlapConst, mul_assoc _ ((1 + _) ^ _)]
  apply sum_by_vertices _ hn (by positivity)
  rintro ⟨f, g⟩
  dsimp only
  split
  next h =>
    have hd := card_union_le (edges (line j) f) (edges (line k) g)
    rw [edges_line_card, edges_line_card] at hd
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left (present_bound hδ hη ht _) (by positivity)).trans
      (rank_weight hn1 (by positivity) hN (hr f g h) hd)
  next => rw [mul_zero]; positivity

/-- All pairs sharing a vertex, including the diagonal. -/
theorem overlap_bound (j k : ℕ) (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hN : 2 * R ^ 2 / δ ≤ n) :
    (∑ f : Placement j n, ∑ g : Placement k n,
      if SharesVertex f g then graphAvg η τ (fun a =>
        if ∀ e ∈ edges (line j) f ∪ edges (line k) g, a e = true then 1 else 0)
      else 0) ≤ overlapConst j k (2 * R ^ 2 / δ) * n := by
  simpa only [pow_one] using controlled_sum (j := j) (k := k) SharesVertex 1 hδ hη ht hn hN
    (fun _ _ h => overlap_rank h)

/-- Off-diagonal contribution when both endpoints agree. -/
theorem different_bound (j k : ℕ) (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hN : 2 * R ^ 2 / δ ≤ n) :
    (∑ f : Placement j n, ∑ g : Placement k n,
      if DifferentPaths f g then graphAvg η τ (fun a =>
        if ∀ e ∈ edges (line j) f ∪ edges (line k) g, a e = true then 1 else 0)
      else 0) ≤ overlapConst j k (2 * R ^ 2 / δ) := by
  simpa only [pow_zero, mul_one] using controlled_sum (j := j) (k := k) DifferentPaths 0
    hδ hη ht hn hN (fun _ _ h => different_rank h)

end GraphClustering.LocalLaw
end
