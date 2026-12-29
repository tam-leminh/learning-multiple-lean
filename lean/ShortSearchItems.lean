module

public import ShortSearchMean

/-! Index the comparison vector by actual entries of the finite lists. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open GraphClustering.Cycle Replicate ShortGaussian MatrixSearch

variable {I Ω : Type} {m n p d J l j : ℕ} {C K a ε b r : ℝ}
variable {s : General.Setup I Ω m n p} {g : I}

abbrev Item (l : ℕ) (L : ℕ → Finset I) := ↥(General.grid l L).toFinset

variable {L : ℕ → Finset I}

def level (i : Item l L) : ℕ := i.val.1

def entry (i : Item l L) : I := i.val.2

def item (hj : j ∈ Icc 1 l) (hg : g ∈ L j) : Item l L :=
  ⟨(j,g),List.mem_toFinset.mpr (General.mem_grid.mpr ⟨hj,hg⟩)⟩

theorem level_mem (i : Item l L) : level i ∈ Icc 1 l :=
  (General.mem_grid.mp (List.mem_toFinset.mp i.property)).1

theorem entry_mem (i : Item l L) : entry i ∈ L (level i) :=
  (General.mem_grid.mp (List.mem_toFinset.mp i.property)).2

theorem level_card (L : ℕ → Finset I) (l j : ℕ) :
    (univ.filter fun i : Item l L => level i = j).card ≤ (L j).card := by
  refine card_le_card_of_injOn entry ?_ ?_
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    exact entry_mem i
  intro i hi k hk he
  exact Subtype.ext (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm) he)

def data (s : General.Setup I Ω m n p) (l : ℕ) (i : Item l s.entries) :=
  s.A (level i) (entry i)

theorem level_valid (hs : General.Verified s d J C K a ε) (hl : l ≤ J)
    (i : Item l s.entries) : level i ∈ Icc 1 (searchHorizon n) :=
  Icc_subset_Icc_right (hl.trans hs.horizon) (level_mem i)

theorem card_valid (hs : General.Verified s d J C K a ε) (hl : l ≤ J)
    (j : ℕ) (hj : j ∈ Icc 1 l) :
    ((univ.filter fun i : Item l s.entries => level i = j).card:ℝ) ≤
      C * 2^d * ((2:ℝ)^j)^d := by
  have hj' := Icc_subset_Icc_right (hl.trans hs.horizon) hj
  have h := hs.count j hj' 2 (by
    have hu : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith)
  rw [filter_true_of_mem (fun e he => (hs.geometry j hj' e he).2.1),
    one_div,div_inv_eq_mul, mul_pow, ← mul_assoc] at h
  exact (Nat.cast_le.mpr (level_card _ _ _)).trans h

theorem witnesses (hs : General.Verified s d J C K a ε) (hl : l ≤ J) :
    ∃ w : Steps l → Item l s.entries, (∀ j, level (w j) = j.val) ∧
      ∀ j, cycleTime m j.val - slack m C ≤ mean (data s l) level (w j) := by
  have h (j : Steps l) := hs.cover j (Icc_subset_Icc_right hl j.property)
  choose g hg hd using h
  exact ⟨fun j => item j.property (hg j),fun _ => rfl,fun j =>
    close hs (Icc_subset_Icc_right hl j.property) (hg j) (hd j)⟩

theorem hyp_valid (hs : General.Verified s d J C K a ε) (hl : l ≤ J) (hK : 1 ≤ K)
    (x : Item l s.entries × Fin m) :
    Diag.Hyp (4^l) K (log n) (coord (data s l) level x) := by
  have h := (hs.conditional _ (level_valid hs hl x.1) _ (entry_mem x.1)).2.2.2
    0 (Nat.zero_le _) (x.2,true)
  simp only [ScaleData.coordinates, ↓reduceIte] at h
  refine ⟨h.tr2,h.tr4,h.nu,h.x,h.u,h.hx,h.level,?_⟩
  intro k _
  change |throughOrder _ k| ≤ K
  unfold throughOrder
  split <;> simp [hK,zero_le_one.trans hK]

theorem total_eq (hs : General.Verified s d J C K a ε) (hl : l ≤ J)
    (z : ScaleData.Sample m n p) (i : Item l s.entries) :
    total (data s l) level z i = s.score (level i) (entry i) (s.observe z) -
      cycleTime m (level i) - searchPenalty (level i) := by
  have hv := (hs.conditional _ (level_valid hs hl i) _ (entry_mem i)).1
  unfold total data
  rw [← hv]
  rfl

end GraphClustering.ShortSearch
end
