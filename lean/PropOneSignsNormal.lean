module

public import ReflectionNormal
public import PairDirection

/-! A strict Gaussian threshold has zero mean at the origin and positive mean after any positive shift. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {c t δ : ℝ}

def vote (t g : ℝ) : ℝ := if -t < g then 1 else -1

def voteMean (t : ℝ) := ∫ g, vote t g ∂gaussianReal 0 1

theorem vote_measurable (t : ℝ) : Measurable (vote t) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem abs_vote (t g : ℝ) : |vote t g| = 1 := by
  unfold vote
  split <;> norm_num

theorem vote_mem (t : ℝ) : MemLp (vote t) 2 (gaussianReal 0 1) := by
  exact MemLp.of_bound (vote_measurable t).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_vote])

theorem vote_var (t : ℝ) : variance (vote t) (gaussianReal 0 1) ≤ 1 := by
  have h : vote t ^ 2 = (fun _ => (1:ℝ)) := by
    ext g
    rw [Pi.pow_apply,← sq_abs,abs_vote,one_pow]
  rw [variance_eq_sub (vote_mem t),h,integral_const,probReal_univ,one_smul]
  exact sub_le_self _ (sq_nonneg _)

theorem vote_mean (t : ℝ) :
    voteMean t = 2*(gaussianReal 0 1).real (Set.Ioi (-t)) - 1 := by
  have h (g : ℝ) : vote t g = 2 * (Set.Ioi (-t)).indicator (fun _ => (1:ℝ)) g - 1 := by
    rw [vote,Set.indicator_apply]
    simp only [Set.mem_Ioi]
    split <;> norm_num
  unfold voteMean
  simp_rw [h]
  rw [integral_sub (((integrable_const _).indicator measurableSet_Ioi).const_mul _)
    (integrable_const _),integral_const_mul,integral_indicator measurableSet_Ioi,
    setIntegral_const,smul_eq_mul,mul_one,
    integral_const,probReal_univ,one_smul]

theorem vote_zero : voteMean 0 = 0 := by
  have h := Reflection.gaussian_fair (by norm_num : (1:ℝ≥0) ≠ 0)
    (HasLaw.id (μ := gaussianReal 0 1))
  change 2 * gaussianReal 0 1 (Set.Ioi 0) = 1 at h
  rw [vote_mean,neg_zero,sub_eq_zero,measureReal_def]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_one] using
    congrArg ENNReal.toReal h

theorem vote_pos (ht : 0 < t) : 0 < voteMean t := by
  let μ := gaussianReal 0 1
  have hp : 0 < μ.real (Set.Ioo (-t) 0) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.mpr ?_,measure_lt_top _ _⟩
    intro h
    have hz := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0) h
    exact (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr (neg_lt_zero.mpr ht))).ne' hz
  have hdisj : Disjoint (Set.Ioo (-t) 0) (Set.Ioi 0) :=
    Set.disjoint_left.mpr (fun _ hx hy => hx.2.not_gt hy)
  have hs : Set.Ioo (-t) 0 ∪ Set.Ioi 0 ⊆ Set.Ioi (-t) :=
    fun _ h => h.elim (fun h' => h'.1) (fun hx => (neg_lt_zero.mpr ht).trans hx)
  have hm := measureReal_mono (μ := μ) hs
  rw [measureReal_union hdisj measurableSet_Ioi] at hm
  have h0 := vote_zero
  rw [vote_mean,neg_zero] at h0
  rw [vote_mean]
  unfold μ at hm hp
  linarith

def rowLaw (n : ℕ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

instance rowLaw_prob (n : ℕ) : IsProbabilityMeasure (rowLaw n) := by
  unfold rowLaw
  infer_instance

def ballots (a : Fin n → ℝ) (w : Fin n → ℝ) := ∑ i, vote (a i) (w i)

theorem measurable_ballots (a : Fin n → ℝ) : Measurable (ballots a) :=
  Finset.measurable_sum _ fun i _ => (vote_measurable _).comp (measurable_pi_apply i)

theorem ballots_control (a : Fin n → ℝ) :
    MemLp (ballots a) 2 (rowLaw n) ∧
    (∫ w, ballots a w ∂rowLaw n) = ∑ i, voteMean (a i) ∧
    variance (ballots a) (rowLaw n) ≤ n := by
  let μ := fun _ : Fin n => gaussianReal 0 1
  have hi (i : Fin n) : MemLp (fun w : Fin n → ℝ => vote (a i) (w i)) 2 (rowLaw n) :=
    (vote_mem _).comp_measurePreserving (measurePreserving_eval μ i)
  refine ⟨memLp_finsetSum _ fun i _ => hi i,?_,?_⟩
  · unfold ballots
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    exact sum_congr rfl fun i _ =>
      integral_comp_eval (μ := μ) (i := i) (vote_mem _).aestronglyMeasurable
  have h := variance_sum_pi (μ := μ) (X := fun i => vote (a i)) (fun _ => vote_mem _)
  have he : variance (ballots a) (rowLaw n) =
      ∑ i, variance (vote (a i)) (gaussianReal 0 1) := by
    unfold rowLaw
    convert h using 2
    ext w
    simp only [ballots, Finset.sum_apply]
  rw [he]
  simpa using sum_le_sum (s := univ) (fun i _ => vote_var (a i))

theorem ballots_low (a : Fin n → ℝ) (hn : 0 < n) (hδ : 0 < δ)
    (ha : 2*δ*n ≤ ∑ i, voteMean (a i)) :
    (rowLaw n).real {w | ballots a w < δ*n} ≤ (1/δ^2) / n := by
  obtain ⟨hm,he,hv⟩ := ballots_control a
  have hd := meas_ge_le_variance_div_sq hm (show 0 < δ*n by positivity)
  rw [he] at hd
  refine (measureReal_mono (μ := rowLaw n)
    (s₂ := {w | δ*n ≤ |ballots a w - ∑ i, voteMean (a i)|}) ?_).trans ?_
  · intro w hw
    change ballots a w < δ*n at hw
    refine le_trans ?_ (neg_le_abs (ballots a w - ∑ i, voteMean (a i)))
    linarith
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hd).trans ?_
  refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
  field_simp

def bias (z : Fin n → ℝ) (t : ℝ) (i : Fin n) := if 1/2 ≤ z i then t else 0

theorem bias_mean (z : Fin n → ℝ) (t : ℝ) :
    (∑ i, voteMean (bias z t i)) =
      (univ.filter fun i => (1:ℝ)/2 ≤ z i).card * voteMean t := by
  simp only [bias,apply_ite voteMean,vote_zero,← sum_filter,sum_const,nsmul_eq_mul]

end GraphClustering.Recovery
end
