module

public import NetCone

/-! Recovering the omitted moment coordinates and the graph interaction. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


def spread (δ K L : ℝ) := max L ((K+L)/δ)

theorem spread_nonneg (δ K : ℝ) (hL : 0 ≤ L) : 0 ≤ spread δ K L := hL.trans (le_max_left _ _)

theorem missing_coord (hδ : 0 < δ) (hη : InBox δ R η) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ht : |(∑ i, η.1 i * u i) - ∑ i, η.1 i * v i| ≤ K*s^2)
    (hu : ∀ i ≠ 0, |u i - v i| ≤ L*s) : dist u v ≤ spread δ K L * s := by
  let H := fun i => η.1 i * (u i - v i)
  have hm : |∑ i ∈ univ.erase 0, H i| ≤ L*s := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh : ∑ i, η.1 i * (L*s) = L*s := by rw [← sum_mul,hη.total,one_mul]
    refine le_trans (sum_le_sum (g := fun i => η.1 i * (L*s)) ?_)
      ((sum_le_sum_of_subset_of_nonneg (erase_subset 0 univ) ?_).trans_eq hh)
    · intro i hi
      have hp := hδ.le.trans (hη.weight i)
      rw [show H i = η.1 i * (u i - v i) from rfl,abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hu _ (mem_erase.mp hi).1) hp
    exact fun i _ _ => mul_nonneg (hδ.le.trans (hη.weight i)) (by positivity)
  have ht' : |∑ i, H i| ≤ K*s := by
    simp only [H,mul_sub,sum_sub_distrib]
    exact ht.trans (mul_le_mul_of_nonneg_left (by nlinarith) hK)
  have hh : H 0 = (∑ i, H i) - ∑ i ∈ univ.erase 0, H i :=
    eq_sub_of_add_eq' (sum_erase_add _ _ (mem_univ _))
  refine (dist_pi_le_iff (mul_nonneg (spread_nonneg _ _ hL) hs)).mpr fun i => ?_
  rw [Real.dist_eq]
  by_cases hi : i = 0
  · subst i
    have hb : |H 0| ≤ (K+L)*s := by
      rw [hh,add_mul]
      exact (abs_sub _ _).trans (add_le_add ht' hm)
    unfold H at hb
    rw [abs_mul,abs_of_nonneg (hδ.le.trans (hη.weight 0))] at hb
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hη.weight _) (abs_nonneg _)).trans hb
  exact (hu i hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)

theorem Range.block_near (h : Range η δ R τ₀ τ B c)
    (he : Valid η τ₀ τ B e) (hf : Valid η τ₀ τ B f) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hl : Layer η g e f (K*s^2))
    (hu : ∀ i ∈ axes ℓ g, |val f i - val e i| ≤ L*s) :
    blockDist e f ≤ spread δ K L * s := by
  rw [blockDist,dist_comm,Prod.dist_eq]
  apply max_le
  · have ht : |(∑ i, η.1 i * f.1 i) - ∑ i, η.1 i * e.1 i| ≤ K*s^2 := by
      rw [he.total,hf.total,sub_self,abs_zero]; positivity
    exact missing_coord h.pos h.box hs hs' hK hL ht fun i hi =>
      hu (false,i) (by simp [mem_axes,hi])
  by_cases hr : g 2 = true
  · exact missing_coord h.pos h.box hs hs' hK hL (hl.symm.moment hr)
      fun i hi => hu (true,i) (by simp [mem_axes,hi])
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  refine (dist_pi_le_iff (mul_nonneg hL hs)).mpr fun i => ?_
  rw [Real.dist_eq]
  exact hu (true,i) (by simp [mem_axes,hr])

omit [NeZero ℓ] in
theorem triple_dist (e f : Triple ℓ) :
    dist e f = max (blockDist e f) |e.2.2-f.2.2| := by
  simp only [Prod.dist_eq,blockDist,Real.dist_eq,max_assoc]

end GraphClustering.CandidateNet
end
