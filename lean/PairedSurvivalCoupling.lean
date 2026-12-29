module

public import PairedSurvivalGaussian

/-! One coupling simultaneously controls both translated residual
scores, using the same matrix noise for both paths in each replicate. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.Replicate.Paired

open Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
  GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical ProbabilityTheory

variable {m n p J j M : ℕ} {A : Bool → Fin m → Op n} {x : Bool → Fin m → Spike n p}
  {B C d a b L K T : ℝ}


def cutoff (b a : ℝ) (i : ℕ) := b - a * (i:ℝ)^(1/4:ℝ)

def passes (A : Bool → Fin m → Op n) (x : Bool → Fin m → Spike n p) (J : ℕ) (b a : ℝ) :=
  {Z : ArrayData m n p | ∀ u, ∀ i ∈ Icc 1 J,
    score (A u) i (Z + fun r => data (x u r)) ≤ cutoff b a i}

theorem passes_meas (A : Bool → Fin m → Op n) (x : Bool → Fin m → Spike n p)
    (J : ℕ) (b a : ℝ) : MeasurableSet (passes A x J b a) := by
  simp only [passes,Set.ofPred_forall]
  exact .iInter fun _ => .iInter fun _ => .iInter fun _ =>
    measurableSet_le ((mscore _ _).comp (measurable_id.add measurable_const)) measurable_const

theorem sum_centered (h : ∀ u r, Sym (A u r)) (ht : ∀ u r, ‖(x u r).t‖ = 1)
    (ha : ∀ u r, 0 ≤ (x u r).α) (z : Sample m n p) (u : Bool) (i : Fin (J+1)) :
    (∑ r, Coupling.shifted (4^J) (array J h x) Prod.snd z ((u,i),r)) =
      score (A u) i (bundle z + fun r => data (x u r)) - center (A u) (x u) i := by
  rw [← centered_score (h u) (ht u) (ha u)
    (Nat.pow_le_pow_right (by decide : (0:ℕ) < 4) (by omega : i.val ≤ J)) z]
  simp only [signedSum,one_mul]
  rfl

abbrev PairSource (m n p J : ℕ) := Coupling.Sources (Fin m) (Fin p) n (4^J)

theorem discrepancy (hm : 0 < m) (h : ∀ u r, Sym (A u r)) (ht : ∀ u r, ‖(x u r).t‖ = 1)
    (ha : ∀ u r, 0 ≤ (x u r).α) {z : PairSource m n p J}
    (hz : z ∉ Coupling.failure (4^J) (array J h x) Prod.snd (1/m))
    (u : Bool) (i : Fin (J+1)) :
    |score (A u) i (bundle z.1 + fun r => data (x u r)) - center (A u) (x u) i -
      GaussianPath.compare (4^J) (array J h x) z.2 (u,i)| ≤ 1 := by
  rw [← sum_centered h ht ha z.1 u i, GaussianPath.compare, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1/(m:ℝ)) ?_).trans_eq ?_)
  · intro r _
    exact (le_max_left _ _).trans (le_of_not_gt fun he => hz ⟨((u,i),r),he⟩)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

def MeanLower (A : Bool → Fin m → Op n) (x : Bool → Fin m → Spike n p) (j J : ℕ) (L : ℝ) :=
  ∀ u, ∀ i ∈ Icc j J, cycleTime m j - L ≤ center (A u) (x u) i

theorem cover (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ u r, Sym (A u r))
    (ht : ∀ u r, ‖(x u r).t‖ = 1) (hx : ∀ u r, 0 ≤ (x u r).α)
    (hl : MeanLower A x j J L)
    {z : PairSource m n p J} (hz : bundle z.1 ∈ passes A x J b a)
    (hf : z ∉ Coupling.failure (4^J) (array J h x) Prod.snd (1/m)) :
    z.2 ∈ low (GaussianPath.compare (4^J) (array J h x)) j
      (cutoff b a j + L + 1 - cycleTime m j) := by
  intro u i hi
  have hstep := (abs_le.mp (discrepancy hm h ht hx hf u i)).1
  have hcent := hl u i (mem_Icc.mpr ⟨hi,by omega⟩)
  have hs : score (A u) i (bundle z.1 + fun r => data (x u r)) ≤ cutoff b a i := by
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · rw [h0,score_zero,cutoff,Nat.cast_zero,zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),
        mul_zero,sub_zero]
      exact hb
    exact hz u i (mem_Icc.mpr ⟨hpos,by omega⟩)
  have hu : cutoff b a i ≤ cutoff b a j :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (by exact_mod_cast hi) (by norm_num)) ha)
  linarith only [hstep,hcent,hs,hu]

theorem restrict_le [NeZero n] (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : 1 ≤ B) (hr : ∀ u r, Regular B (A u r) (x u r)) (hs : Separated A j d)
    (hl : MeanLower A x j J L) (hg : GaussianBound m d K)
    (hJ : 0 < J) (hj : j ≤ J/2)
    {ρ : Measure (PairSource m n p J)} (hρ : Coupling.Coupled ρ) {δ : ℝ}
    (hf : ρ.real (Coupling.failure (4^J) (array J (fun u r => (hr u r).symm) x)
      Prod.snd (1/m)) ≤ δ) :
    (standard m n p).real (passes A x J b a) ≤
      K / J * exp (cutoff b a j + L + 1 - cycleTime m j + cycleTime m j/2) + δ := by
  let h := fun u r => (hr u r).symm
  let F := Coupling.failure (4^J) (array J h x) Prod.snd (1/m)
  let G := GaussianPath.compare (4^J) (array J h x)
  let y := cutoff b a j + L + 1 - cycleTime m j
  let _ : IsProbabilityMeasure ρ := hρ.prob
  have hp : MeasurePreserving Prod.fst ρ (raw m n p) := ⟨measurable_fst,hρ.left⟩
  have hq : MeasurePreserving Prod.snd ρ (Cycle.noise (ShortGaussian.Source m n (4^J))) :=
    ⟨measurable_snd,hρ.right⟩
  have ht := (bundle_law m n p).comp hp
  have hcov : (bundle ∘ Prod.fst) ⁻¹' passes A x J b a ⊆
      Prod.snd ⁻¹' low G j y ∪ F := by
    intro z hz
    by_cases he : z ∈ F
    · exact Or.inr he
    exact Or.inl (cover hm ha hb h (fun u r => (hr u r).unit)
      (fun u r => (hr u r).alpha (zero_lt_one.trans_le hB)) hl hz he)
  rw [← ht.measureReal_preimage (passes_meas A x J b a).nullMeasurableSet]
  refine (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans (add_le_add ?_ hf))
  rw [hq.measureReal_preimage (low_meas (compare_meas _ _) j y).nullMeasurableSet]
  exact hg h x hJ hj (fun u r => (hr u r).trace) hs y

end GraphClustering.Replicate.Paired
end
