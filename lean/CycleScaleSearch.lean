module
public import CycleScaleScores

/-! Appendix I, the two comparisons for all the replicates. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace GraphClustering.Cycle.ScaleData

variable {n p m j h : ℕ} {u l ε B : ℝ} {A : Fin m → ScaleData n p}

def allowance (m : ℕ) (B : ℝ) : ℝ := 1 + m * (B + 5 + Real.exp 1)

private theorem time_eq (m j : ℕ) : cycleTime m j = m * cycleTime 1 j := by
  simp [cycleTime]

theorem center_upper (ha : ∀ i, (A i).Accurate u l ε) (hs : Shell j h u l ε B)
    (hB : 0 ≤ B) (hsep : h < j → 1/8 ≤ (4:ℝ)^h*(1-u)) :
    center A j ≤ cycleTime m h + allowance m B := by
  have hh := sum_le_card_nsmul univ (fun i => prefixMean (4^j) (A i).level)
    (cycleTime 1 h + (4+exp 1/2)) (fun i _ => mean_upper (ha i) hs hsep)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [center, time_eq, allowance]
  linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hB,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (exp_pos 1).le,Nat.cast_nonneg (α:=ℝ) m]

theorem center_lower (ha : ∀ i, (A i).Accurate u l ε) (hs : Shell j j u l ε B)
    (hB : 0 ≤ B) (hnear : (4:ℝ)^j*(ε + |1-l|) ≤ 1) :
    cycleTime m j - allowance m B ≤ center A j := by
  have hh := sum_le_sum (s := univ) fun (i : Fin m) _ => mean_lower (ha i) hs hnear
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [center,time_eq,allowance]
  linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hB,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (exp_pos 1).le,Nat.cast_nonneg (α:=ℝ) m]

theorem compVar_upper [NeZero n] (ha : ∀ i, (A i).Accurate u l ε)
    (hs : Shell j h u l ε B) (hB : 0 ≤ B) :
    max 1 (compVar A j h) ≤ cycleTime m j - cycleTime m h + allowance m B := by
  have hh := sum_le_sum (s := univ) fun (i : Fin m) _ => comparison_upper (ha i) hs
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← compVar_eq] at hh
  rw [time_eq m j,time_eq m h,allowance]
  apply max_le
  · have ht : cycleTime 1 h ≤ cycleTime 1 j := by
      simp only [cycleTime,Nat.cast_one,one_mul]
      exact sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (Nat.pow_le_pow_right (by decide) hs.index))
        (fun _ _ _ => by positivity)
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (show 0 ≤ B + 5 + exp 1 by positivity)]
  · linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (exp_pos 1).le,
      Nat.cast_nonneg (α:=ℝ) m]

variable {C C₀ a y : ℝ}

def DifferenceMoments (A : Fin m → ScaleData n p) (j h : ℕ) (C C₀ a : ℝ) : Prop :=
  ScoreMomentEstimate (Measure.pi fun _ : Fin m => noise (Fin n × Fin p))
    (fun z => ∑ i : Fin m × Bool, signs i * (coordinates (4^h) A i).centered (4^j) (z i.1))
    (2 * C₀ * log n) (max 1 (compVar A j h)) C a

theorem upper_tail [NeZero n] (ht : SearchTails.{0} C C₀ a n)
    (ha : ∀ i, (A i).Accurate u l ε) (hs : Shell j h u l ε B) (hB : 0 ≤ B)
    (hsep : h < j → 1/8 ≤ (4:ℝ)^h*(1-u)) (ha0 : 0 ≤ a)
    (hm : DifferenceMoments A j h C C₀ a)
    (hr : cycleTime m j + searchPenalty j + y ≤ C₀ * log n) :
    (Measure.pi fun _ : Fin m => noise (Fin n × Fin p)).real
      {z | purePrefix A h z + y < candidate A j z - cycleTime m j - searchPenalty j} ≤
      searchTailBound (allowance m B) y m j h := by
  let _ : IsProbabilityMeasure (noise (Fin n × Fin p)) := by unfold noise; infer_instance
  unfold DifferenceMoments at hm
  simp_rw [centered_eq A hs.index] at hm
  exact ht.upper ha0 (by unfold allowance; positivity) (le_max_left _ _)
    (compVar_upper ha hs hB) (center_upper ha hs hB hsep) hm hr

theorem lower_tail [NeZero n] (ht : SearchTails.{0} C C₀ a n)
    (ha : ∀ i, (A i).Accurate u l ε) (hs : Shell j j u l ε B) (hB : 0 ≤ B)
    (hnear : (4:ℝ)^j*(ε + |1-l|) ≤ 1) (ha0 : 0 ≤ a)
    (hm : DifferenceMoments A j j C C₀ a)
    (hr : searchPenalty j + y ≤ C₀ * log n) :
    (Measure.pi fun _ : Fin m => noise (Fin n × Fin p)).real
      {z | candidate A j z - cycleTime m j - searchPenalty j < purePrefix A j z - 2 * searchPenalty j - y} ≤
      searchTailBound (allowance m B) y m j j := by
  let _ : IsProbabilityMeasure (noise (Fin n × Fin p)) := by unfold noise; infer_instance
  unfold DifferenceMoments at hm
  simp_rw [centered_eq A hs.index] at hm
  exact ht.lower ha0 (by unfold allowance; positivity) (le_max_left _ _)
    (by simpa only [sub_self,zero_add] using compVar_upper ha hs hB) (center_lower ha hs hB hnear) hm hr

end GraphClustering.Cycle.ScaleData
end
