module

public import ReplicateScores

/-! One-sided score cutoff for arbitrary deterministic thresholds, including the trivial range. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle GraphClustering.Cycle.Multi
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {j J D M : ℕ} {A : Fin m → Op n} {a : Fin m → Spike n p}
variable {C C₀ K T b κ : ℝ}

def tailConst (m : ℕ) (K : ℝ) := 2 * exp (2 + m*(K/2))

theorem tailConst_pos (m : ℕ) (K : ℝ) : 0 < tailConst m K := by
  unfold tailConst
  positivity

theorem time_nonneg (m j : ℕ) : 0 ≤ cycleTime m j := by
  unfold cycleTime
  positivity

theorem tail_sum {t r : ℝ} (ht : 0 ≤ t) (h : r ≤ 1)
    (hs : 0 ≤ t - m*(K/2) - κ →
      r ≤ 2 * exp (3/2) * exp ((max 1 t)/2 - (t - m*(K/2) - κ))) :
    r ≤ tailConst m K * exp (-t/2 + κ) := by
  rw [tailConst,mul_assoc,← exp_add]
  by_cases hb : 0 ≤ t - m*(K/2) - κ
  · refine (hs hb).trans ?_
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    rcases le_total 1 t with hh|hh <;> simp [hh] <;> linarith
  · have he : 0 ≤ 2 + m*(K/2) + (-t/2 + κ) := by linarith
    exact h.trans (by linarith [Real.one_le_exp_iff.mpr he])

theorem raw_tail [NeZero n] (h : ∀ i, Sym (A i)) (ht : ∀ i, ‖(a i).t‖ = 1)
    (ha : ∀ i, 0 ≤ (a i).α) (htr : ∀ i, tr (A i ^ 2) = n)
    (hs : ∀ i, -1 ≤ (a i).rate (A i)) (hb : ∀ i, (4:ℝ)^j * |(a i).rate (A i)-1| ≤ K)
    (hj : 4^j ≤ M) (hk : 0 ≤ K) (hc : 1 ≤ C) (hm : (m:ℝ) ≤ C)
    (hk' : cycleTime m j + |κ| ≤ C₀ * log n)
    (ho : ScoreBounds M C C₀ (log n) (coordinates h a j) id) :
    (raw m n p).real {z | score A j (bundle z + fun i => data (a i)) ≤ κ} ≤
      tailConst m K * exp (-cycleTime m j/2 + κ) := by
  refine tail_sum (time_nonneg m j) measureReal_le_one ?_
  intro hy
  have he := (ho.tails (fun _ => 1) (by simpa using hm)
    (fun _ => by simpa using hc) (max 1 (cycleTime m j)) _ (-1)
    (by rw [score_variance h a htr hj]) (by norm_num) hy).2
      (by linarith [abs_nonneg κ,neg_le_abs κ,
        show 0 ≤ (m:ℝ)*(K/2) by positivity])
  refine le_trans (measureReal_mono ?_ (measure_ne_top (raw m n p) _)) he
  intro z hz
  change score A j _ ≤ κ at hz
  simp only [Set.mem_ofPred_eq,centered_score h ht ha hj]
  linarith only [hz,score_center hs hb]

theorem barrier_tail [NeZero n] (h : ∀ i, Sym (A i)) (ht : ∀ i, ‖(a i).t‖ = 1)
    (ha : ∀ i, 0 ≤ (a i).α) (htr : ∀ i, tr (A i ^ 2) = n)
    (hs : ∀ i, -1 ≤ (a i).rate (A i)) (hb : ∀ i, (4:ℝ)^j * |(a i).rate (A i)-1| ≤ K)
    (hj : 4^j ≤ M) (hk : 0 ≤ K) (hc : 1 ≤ C) (hm : (m:ℝ) ≤ C)
    (hk' : cycleTime m j + |κ| ≤ C₀ * log n)
    (ho : ScoreBounds M C C₀ (log n) (coordinates h a j) id) :
    standard m n p {Z | score A j (Z + fun i => data (a i)) ≤ κ} ≤
      ENNReal.ofReal (tailConst m K) * ex (-cycleTime m j/2 + κ) := by
  have hset : MeasurableSet {Z : ArrayData m n p | score A j (Z + fun i => data (a i)) ≤ κ} :=
    measurableSet_le ((mscore A j).comp (measurable_id.add measurable_const)) measurable_const
  rw [← (bundle_law m n p).measure_preimage hset.nullMeasurableSet,ex,
    ← ENNReal.ofReal_mul (tailConst_pos m K).le]
  have he := ENNReal.ofReal_le_ofReal (raw_tail h ht ha htr hs hb hj hk hc hm hk' ho)
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  exact he


end GraphClustering.Replicate
end
