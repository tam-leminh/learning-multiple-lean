module
public import PathWalkShapeCount

/-! Sum placement estimates over one pattern. Rooted products save a factor
of n because their relabelings fix the deleted vertex. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Finset
open scoped Classical

variable {K n L : ℕ} {B C : ℝ} {o : Option (Fin n)} {a : Mask K}
    {w : (Fin K → Seg n L) → ℝ}

private theorem cancel_placements (hn : 0 < n) {e g : ℕ} (hg : g ≤ e) (o : Option (Fin n)) :
    (n:ℝ) ^ (e + (if o.isSome then 0 else 1) - g) / (n:ℝ)^e =
      (if o.isSome then 1 else (n:ℝ)) / (n:ℝ)^g := by
  rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, Nat.sub_add_cancel (by omega),
    pow_add, mul_comm]
  cases o <;> simp

/-- The two versions of (43), with arbitrary weights dominated by the
per-placement estimate. Discarded placements have weight zero. -/
theorem fiber_cost (hK : 0 < K) (hn : 0 < n) (hB : 0 < B) (hC : 1 ≤ C)
    (hw0 : ∀ p, ¬ Good p o a → w p = 0)
    (hw : ∀ p, Good p o a → w p ≤
      C^(excess p o a + 1) * B^(edges p o a).card / (n:ℝ)^(edges p o a).card)
    (p : Fin K → Seg n L) (hp : Good p o a) :
    (∑ q with Same p q o, w q) ≤
      C^(excess p o a + 1) * ((if o.isSome then 1 else (n:ℝ)) / (n:ℝ)^(excess p o a)) *
        B^(edges p o a).card := by
  have hC' := zero_lt_one.trans_le hC
  let W := C^(excess p o a + 1) * B^(edges p o a).card / (n:ℝ)^(edges p o a).card
  have hW : 0 ≤ W := by unfold W; positivity
  have hh : ∀ q ∈ univ.filter (fun q => Same p q o), w q ≤ W := by
    intro q hq
    have hs := (mem_filter.mp hq).2
    by_cases hg : Good q o a
    · unfold W
      rw [hs.excess_eq a, hs.edges_card a]
      exact hw q hg
    · rw [hw0 q hg]
      exact hW
  refine (sum_le_sum hh).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc := Nat.cast_le (α := ℝ) |>.mpr (same_card p o a hp.1)
  rw [Nat.cast_pow] at hc
  refine le_trans (mul_le_mul_of_nonneg_right hc hW) ?_
  rw [← cancel_placements hn (excess_le p o a hK) o]
  unfold W
  exact le_of_eq (by ring)

end GraphClustering.Path.Walk
end
