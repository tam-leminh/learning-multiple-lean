module

public import GraphInputsBase

/-! One independent uniform real per vertex suffices to sample the fitted posterior. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}

variable {q : Fin ℓ → ℝ} {i j : Fin ℓ} {u : ℝ}


def unit : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance unit_probability : IsProbabilityMeasure unit := by
  constructor
  simp [unit]

def left (q : Fin ℓ → ℝ) (i : Fin ℓ) := ∑ j ∈ Iio i, q j
def right (q : Fin ℓ → ℝ) (i : Fin ℓ) := ∑ j ∈ Iic i, q j
def strip (q : Fin ℓ → ℝ) (i : Fin ℓ) := Set.Ico (left q i) (right q i)

def sample (q : Fin ℓ → ℝ) (u : ℝ) : Fin ℓ :=
  if h : ∃ i, u ∈ strip q i then h.choose else 0

omit [NeZero ℓ] in
theorem right_sub_left (q : Fin ℓ → ℝ) (i : Fin ℓ) : right q i - left q i = q i := by
  rw [right,← insert_Iio,sum_insert (by simp),left,add_sub_cancel_right]

omit [NeZero ℓ] in
theorem right_le_left (hq : ∀ i, 0 ≤ q i) (hij : i < j) : right q i ≤ left q j :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt hij)) (fun k _ _ => hq k)

omit [NeZero ℓ] in
theorem strip_subset (hq : ∀ i, 0 ≤ q i) (ht : ∑ i, q i = 1) (i : Fin ℓ) :
    strip q i ⊆ Set.Ico 0 1 := by
  apply Set.Ico_subset_Ico
  · exact sum_nonneg fun j _ => hq j
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hq j)).trans_eq ht

theorem sample_eq (hq : ∀ i, 0 ≤ q i) (hi : u ∈ strip q i) : sample q u = i := by
  have h : ∃ i, u ∈ strip q i := ⟨i,hi⟩
  rw [sample,dite_eq_left h]
  have hx := h.choose_spec
  rcases lt_trichotomy h.choose i with hl|he|hr
  · exact False.elim (hx.2.not_ge ((right_le_left hq hl).trans hi.1))
  · exact he
  exact False.elim (hi.2.not_ge ((right_le_left hq hr).trans hx.1))

theorem strip_cover (ht : ∑ i, q i = 1) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    ∃ i, u ∈ strip q i := by
  let S := univ.filter fun i => u < right q i
  obtain ⟨i,hi⟩ := (univ : Finset (Fin ℓ)).exists_max_image id univ_nonempty
  have hfull : Iic i = univ := eq_univ_iff_forall.mpr
    fun j => mem_Iic.mpr (hi.2 j (mem_univ _))
  have hs : S.Nonempty := ⟨i,mem_filter.mpr
    ⟨mem_univ _,by rw [right,hfull,ht]; exact hu.2⟩⟩
  let k := S.min' hs
  refine ⟨k,?_,(mem_filter.mp (min'_mem _ hs)).2⟩
  rcases (Iio k).eq_empty_or_nonempty with he|he
  · rw [left,he,sum_empty]
    exact hu.1
  let j := (Iio k).max' he
  have hj : j < k := mem_Iio.mp (max'_mem _ he)
  have h : Iio k = Iic j := by
    ext a
    exact ⟨fun ha => mem_Iic.mpr (le_max' _ _ ha),
      fun ha => mem_Iio.mpr ((mem_Iic.mp ha).trans_lt hj)⟩
  rw [left,h]
  exact le_of_not_gt fun hh => hj.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _,hh⟩))

theorem sample_preimage (hq : ∀ i, 0 ≤ q i) (ht : ∑ i, q i = 1) (i : Fin ℓ) :
    sample q ⁻¹' {i} = strip q i ∪ if i = 0 then (Set.Ico 0 1)ᶜ else ∅ := by
  ext u
  change sample q u = i ↔ _
  constructor
  · rintro rfl
    by_cases hu : u ∈ Set.Ico (0:ℝ) 1
    · obtain ⟨j,hj⟩ := strip_cover ht hu
      exact Or.inl (by rw [sample_eq hq hj]; exact hj)
    have h : ¬∃ i, u ∈ strip q i := fun ⟨j,hj⟩ => hu (strip_subset hq ht j hj)
    right
    rw [sample,dite_eq_right h,ite_eq_left rfl]
    exact hu
  · rintro (hu|hu)
    · exact sample_eq hq hu
    split at hu
    · subst i
      have h : ¬∃ i, u ∈ strip q i := fun ⟨j,hj⟩ => hu (strip_subset hq ht j hj)
      exact dite_eq_right h
    contradiction

theorem measurable_sample (hq : ∀ i, 0 ≤ q i) (ht : ∑ i, q i = 1) :
    Measurable (sample q) := by
  apply measurable_to_countable
  intro y
  rw [sample_preimage hq ht]
  exact measurableSet_Ico.union (by split <;> measurability)

theorem sample_mass (hq : ∀ i, 0 ≤ q i) (ht : ∑ i, q i = 1) (i : Fin ℓ) :
    unit (sample q ⁻¹' {i}) = ENNReal.ofReal (q i) := by
  have hm := (measurable_sample hq ht) (measurableSet_singleton i)
  rw [unit,Measure.restrict_apply hm,sample_preimage hq ht,Set.union_inter_distrib_right,
    Set.inter_eq_self_of_subset_left (strip_subset hq ht i)]
  have h : (if i = 0 then (Set.Ico (0:ℝ) 1)ᶜ else ∅) ∩ Set.Ico 0 1 = ∅ := by
    split <;> simp
  rw [h,Set.union_empty,strip,Real.volume_Ico,right_sub_left]

end GraphClustering.GraphSample
end
