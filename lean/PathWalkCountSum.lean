module

public import PathWalkCountCodes
public import PathWalkShapeCost

/-! Sum orbit weights over one representative set. The mask and the
optional root are held fixed. The weights may vary among placements of
the same pattern, as only the common upper bound is used. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk.Counting
open Finset
open scoped Classical

variable {K n L : ℕ} {p : Fin K → Seg n L} {o : Option (Fin n)} {a : Mask K}

variable {s : Finset (Fin K → Seg n L)} {B C : ℝ}
    {w : (Fin K → Seg n L) → ℝ}

def fiber (o : Option (Fin n)) (w : (Fin K → Seg n L) → ℝ)
    (p : Fin K → Seg n L) : ℝ := ∑ q with Same p q o, w q

/-- Exact partition, also valid for signed weights. -/
theorem Representatives.partition (hs : Representatives s o a)
    (hw0 : ∀ p, ¬ Good p o a → w p = 0)
    (P : (Fin K → Seg n L) → Prop) [DecidablePred P]
    (hinv : ∀ p q, Same p q o → (P p ↔ P q)) :
    (∑ q with P q, w q) = ∑ p ∈ s with P p, fiber o w p := by
  rw [sum_filter P w]
  calc
    _ = ∑ q, ∑ p ∈ s with P p, if Same p q o then w q else 0 := by
      refine sum_congr rfl fun q _ => ?_
      by_cases hg : Good q o a
      · by_cases hq : P q
        · obtain ⟨p,hp,hpq⟩ := hs.cover q hg
          have hm : p ∈ s.filter P := mem_filter.mpr ⟨hp, (hinv _ _ hpq).mpr hq⟩
          rw [sum_eq_single_of_mem p hm, ite_eq_left hq, ite_eq_left hpq]
          intro r hr hne
          exact ite_eq_right fun hrq => hne (hs.unique r (mem_filter.mp hr).1 p hp
            (hrq.trans hpq.symm))
        · rw [ite_eq_right hq]
          exact (sum_eq_zero fun r hr => ite_eq_right fun hrq =>
            hq ((hinv r q hrq).mp (mem_filter.mp hr).2)).symm
      · simp [hw0 q hg]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => (sum_filter (fun q => Same p q o) w).symm

theorem Representatives.partition_all (hs : Representatives s o a)
    (hw0 : ∀ p, ¬ Good p o a → w p = 0) :
    (∑ q, w q) = ∑ p ∈ s, fiber o w p := by
  simpa only [filter_true] using hs.partition hw0 (fun _ => True) (fun _ _ _ => Iff.rfl)

theorem Representatives.partition_cycles (hs : Representatives s o a)
    (hw0 : ∀ p, ¬ Good p o a → w p = 0) :
    (∑ q with 0 < excess q o a, w q) = ∑ p ∈ s with 0 < excess p o a, fiber o w p :=
  hs.partition hw0 _ (fun _ _ h => by rw [h.excess_eq a])

def scale (o : Option (Fin n)) : ℝ := if o.isSome then 1 else (n:ℝ)

theorem scale_pos (hn : 0 < n) (o : Option (Fin n)) : 0 < scale o := by
  unfold scale
  split <;> positivity

theorem scale_le (hn : 0 < n) (o : Option (Fin n)) : scale o ≤ n := by
  unfold scale
  split
  · exact_mod_cast hn
  · exact le_rfl

theorem fiber_nonneg (o : Option (Fin n)) (hw : ∀ p, 0 ≤ w p) (p : Fin K → Seg n L) :
    0 ≤ fiber o w p := sum_nonneg fun q _ => hw q

/-- Normalize the common placement bound by n for unrooted patterns and
by one for patterns rooted at a prescribed vertex. -/
theorem Representatives.normalized (hs : Representatives s o a)
    (hK : 0 < K) (hn : 0 < n) (hB : 0 < B) (hC : 1 ≤ C)
    (hw : ∀ p, 0 ≤ w p) (hw0 : ∀ p, ¬ Good p o a → w p = 0)
    (hb : ∀ p, Good p o a → w p ≤
      C^(excess p o a + 1) * B^(edges p o a).card / (n:ℝ)^(edges p o a).card)
    {A : ℝ} (hA : C ≤ A) :
    ∀ p ∈ s, |fiber o w p / scale o| ≤
      A^(excess p o a + 1) * (1 / (n:ℝ)^(excess p o a)) * B^(edges p o a).card := by
  intro p hp
  have hz := scale_pos hn o
  rw [abs_of_nonneg (div_nonneg (fiber_nonneg o hw p) hz.le), div_le_iff₀ hz]
  refine (fiber_cost hK hn hB hC hw0 hb p (hs.good p hp)).trans ?_
  have hc := le_trans zero_le_one hC
  have h : 0 ≤ scale o / (n:ℝ)^(excess p o a) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hA _) h) (pow_nonneg hB.le _)) ?_
  exact le_of_eq (by unfold scale; ring)

end GraphClustering.Path.Walk.Counting
end
