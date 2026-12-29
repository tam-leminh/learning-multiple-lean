module

public import ReplicateRegular
public import Exclusion
public import FewSlope

/-! Apply Lemma 22 to zero shifts, using one coordinate per replicate. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Replicate GraphClustering.Cycle GraphClustering.Cycle.Multi
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {H : Fin m → Op n} {M : ℕ} {w y C₀ : ℝ}


def noiseTerms (p : ℕ) (h : ∀ i, WeightOK (H i)) (j : ℕ) :
    Fin m → Coordinate (Fin n) (Fin p) :=
  fun i => ⟨entries (H i),symm_entries (h i).symm,0,le_rfl,0,0,throughOrder (4^j)⟩

theorem noise_hyp (h : ∀ i, WeightOK (H i)) (hn : 0 < n) (hc : 1 ≤ C)
    (h4 : ∀ i, tr (H i ^ 4)/n ≤ C) (p M j : ℕ) (i : Fin m) :
    Diag.Hyp M C (log n) (noiseTerms p h j i) := by
  have h0 := zero_le_one.trans hc
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  constructor
  · simpa only [noiseTerms,Fintype.card_fin,trace_entries_pow] using (h i).trace
  · simp only [noiseTerms,Fintype.card_fin,trace_entries_pow]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (h4 i)
  · exact h0
  · simpa [noiseTerms] using h0
  · simpa [noiseTerms] using h0
  · simpa [noiseTerms] using mul_nonneg h0 hl
  · simp [noiseTerms,Coordinate.level,signal]
    positivity
  · intro k _
    simp only [noiseTerms,throughOrder]
    split <;> simp <;> linarith

theorem noise_sum (h : ∀ i, WeightOK (H i)) (hj : 4^j ≤ M) (w : ℝ) (z : Sample m n p) :
    signedSum M (noiseTerms p h j) id (fun _ => w) z = w * score H j (bundle z) := by
  rw [Replicate.score,mul_sum]
  refine sum_congr rfl fun i _ => congrArg (w * ·) ?_
  have hzero : weightedMean M (throughOrder (4^j)) 0 = 0 := by
    apply sum_eq_zero
    intro k hk
    have hk' : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    rw [zero_pow hk',mul_zero]
  simp only [id_eq,Coordinate.centered,Coordinate.value,Coordinate.level,Coordinate.offset,
    noiseTerms,signal,Cycle.shift,zero_mul,mul_zero,Real.sqrt_zero,zero_smul,add_zero,
    hzero,sub_zero,short_score hj]
  rfl

theorem noise_var [NeZero n] (p : ℕ) (h : ∀ i, WeightOK (H i)) (hj : 4^j ≤ M) (w : ℝ) :
    comparisonVar M (noiseTerms p h j) id (fun _ => w) = w^2 * cycleTime m j := by
  have he (i : Fin m) : (entries (H i) ^ 2).trace = (n:ℝ) := by
    rw [trace_entries_pow,(h i).trace]
  simp only [comparisonVar,replicateForm,id_eq,sum_ite_eq,mem_univ,ite_true,
    Coordinate.comparison,noiseTerms,comparison_short (he _) hj]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← time_eq]
  ring

theorem score_tail [NeZero n] (h : ∀ i, WeightOK (H i)) (hj : 4^j ≤ M)
    (hw : 0 < w) (hw' : w ≤ C) (hm : (m:ℝ) ≤ C)
    (hy : 0 ≤ y) (hy' : y ≤ C₀*log n)
    (ho : ScoreBounds M C C₀ (log n) (noiseTerms p h j) id) :
    (standard m n p).real {Z | y ≤ w * Replicate.score H j Z} ≤
      2 * exp (3/2) * exp ((1+w^2*cycleTime m j)/2-y) := by
  have hset : MeasurableSet {Z : ArrayData m n p | y ≤ w * Replicate.score H j Z} :=
    measurableSet_le measurable_const (measurable_const.mul (mscore H j))
  have hvar : max 1 (comparisonVar M (noiseTerms p h j) id (fun _ => w)) ≤
      1+w^2*cycleTime m j := by
    rw [noise_var p h hj]
    exact max_le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg w) (time_nonneg m j)))
      (le_add_of_nonneg_left zero_le_one)
  have ht := (ho.tails (fun _ => w) (by simpa [hw.ne'] using hm)
    (fun _ => by rwa [abs_of_pos hw]) _ y 1 hvar (by norm_num) hy).2 hy'
  rw [measureReal_def,← (bundle_law m n p).measure_preimage hset.nullMeasurableSet]
  simpa only [measureReal_def,noise_sum h hj,one_mul,Set.preimage_ofPred_eq] using ht

end GraphClustering.Few
end
