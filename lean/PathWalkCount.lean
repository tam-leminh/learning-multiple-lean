module

public import PathWalkCountSum

/-! Lemma 18, Step 3. Sum the placement bounds over all ordered tuples
of simple paths. The constants are uniform over cutoffs, endpoint masks,
optional roots, and weights dominated by the per-placement estimate. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Filter Finset Counting
open scoped Classical

/-- Unrooted walk tuples cost at most D n. A fixed root removes the
factor n. The cyclic contribution is bounded by D in either case. -/
theorem walk_sums {K : ℕ} {B C : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hB1 : B < 1) (hC : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ L : ℕ, (1 < L → 1 < (n:ℝ) * B ^ (3 * (L-1))) →
      ∀ (o : Option (Fin n)) (a : Mask K) (w : (Fin K → Seg n L) → ℝ),
        (∀ p, 0 ≤ w p) → (∀ p, ¬ Good p o a → w p = 0) →
        (∀ p, Good p o a → w p ≤
          C^(excess p o a + 1) * B^(edges p o a).card / (n:ℝ)^(edges p o a).card) →
        (∑ p, w p) ≤ D * (if o.isSome then 1 else (n:ℝ)) ∧
        (∑ p with 0 < excess p o a, w p) ≤ D := by
  let A := max C ((K:ℝ) + ((1+2*K : ℕ):ℝ) + 2)
  have hA : C ≤ A := le_max_left _ _
  have hA' : (K:ℝ) + ((1+2*K : ℕ):ℝ) + 2 ≤ A := le_max_right _ _
  obtain ⟨D,hD,hbound⟩ := pattern_bounds.{0} hB hB1 (hC.trans hA) hK
    (Pattern.codeRank K (1+2*K))
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_gt_atTop 0, hbound] with n hn hb
  intro L hL o a w hw hw0 hh
  obtain ⟨s,hs⟩ := representatives_exist (L := L) o a
  have hz := scale_pos hn o
  have hf (p) : 0 ≤ fiber o w p / Counting.scale o := div_nonneg (fiber_nonneg o hw p) hz.le
  obtain ⟨h₁,h₂⟩ := hb L hL (hs.counts hA') (fun p => fiber o w p / Counting.scale o)
    (hs.normalized hK hn hB hC hw hw0 hh hA)
  simp only [abs_of_nonneg (hf _), ← sum_div] at h₁ h₂
  rw [hs.partition_all hw0, hs.partition_cycles hw0]
  refine ⟨(div_le_iff₀ hz).mp h₁, ((div_le_iff₀ hz).mp h₂).trans ?_⟩
  have hd := le_trans zero_le_one hD
  exact (mul_le_mul_of_nonneg_left (scale_le hn o) (show 0 ≤ D / n by positivity)).trans_eq
    (div_mul_cancel₀ D (by positivity))

end GraphClustering.Path.Walk
end
