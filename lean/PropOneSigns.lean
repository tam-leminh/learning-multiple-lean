module

public import PropOneSignsProject

/-! Independent Gaussian projections and a uniform conditional sign-prediction bound. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.Recovery

open GraphClustering.Probe PairCount Likelihood

variable {n p ℓ : ℕ} {c t δ : ℝ}

theorem projection_preserving {u : E p} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun g : Angular.Data n p => Probe.matrix g u)
      (stdGaussian (Angular.Data n p)) (stdGaussian (E n)) := by
  have hm := (Probe.matrix_continuous (I := Fin n)).clm_apply (continuous_const (y := u))
  refine ⟨hm.measurable,?_⟩
  have hs := Probe.split_law (I := Fin n) u hu
  have h := congrArg (fun ν => Measure.map Prod.fst ν) hs
  rw [Measure.map_map measurable_fst (hm.prodMk (Probe.erase_continuous u)).measurable,
    Measure.map_fst_prod] at h
  simp only [Function.comp_def,measure_univ,one_smul] at h
  exact h

theorem remove_lp_preserving :
    MeasurePreserving (fun v : E n => v.ofLp) (stdGaussian (E n)) (rowLaw n) := by
  refine ⟨WithLp.measurable_ofLp _ _,?_⟩
  rw [← map_pi_eq_stdGaussian,Measure.map_map (WithLp.measurable_ofLp _ _) (WithLp.measurable_toLp _ _)]
  change (rowLaw n).map id = rowLaw n
  exact Measure.map_id

theorem signed_rows (r : Fin n → ℝ) (hr : ∀ i, |r i| = 1) :
    MeasurePreserving (fun g : Fin n → ℝ => fun i => r i * g i) (rowLaw n) (rowLaw n) := by
  let μ := fun _ : Fin n => gaussianReal 0 1
  have hi (i : Fin n) : MeasurePreserving (fun x => r i*x) (μ i) (μ i) := by
    refine ⟨measurable_const.mul measurable_id,?_⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hr i) with h | h
    · simp [h]
    simpa [h,μ] using gaussianReal_map_neg (μ := 0) (v := 1)
  exact measurePreserving_pi μ μ hi

theorem prediction_lower {w u : E p} {ν : ℝ} (hc : 0 < c)
    (h : c ≤ √(ν/√((n:ℝ)*p)) * |⟪w,u⟫|) (x : Likelihood.Draw n ℓ)
    (z : Likelihood.Loads n) (hν : 0 < ν) (hn : 0 < n) (hp : 0 < p) (e : Angular.Data n p) :
    ballots (bias z (c/2)) (fun i => orientation x ⟪w,u⟫ i * Probe.matrix e u i) ≤
      |∑ i, PairCount.bit (x i).2 *
          PairCount.bit (predict (Angular.feature ν (Likelihood.signed x z) w + e) u i)| := by
  let y := predict (Angular.feature ν (Likelihood.signed x z) w + e) u
  let R := ∑ i, PairCount.bit (x i).2 * PairCount.bit (y i)
  have hh : PairCount.bit (positive ⟪w,u⟫) * R ≤ |R| := by
    exact (le_abs_self _).trans_eq (by rw [abs_mul, PairCount.abs_bit,one_mul])
  refine le_trans ?_ hh
  unfold R
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  simp only [y,predict,Replicate.matrix_add]
  exact aligned_vote (orientation_abs _ _ _) (projected_bias hc h x z hν hn hp i)

theorem predict_tail {c : ℝ} (hc : 0 < c) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {n p ℓ : ℕ} (x : Likelihood.Draw n ℓ)
      (z : Likelihood.Loads n), (∀ i, z i ∈ Set.Icc (0:ℝ) 2) →
      (n:ℝ)/4 ≤ (univ.filter fun i => (1:ℝ)/2 ≤ z i).card →
      ∀ (w u : E p) (ν : ℝ), ‖u‖ = 1 → 0 < ν → c ≤ √(ν/√((n:ℝ)*p)) * |⟪w,u⟫| →
      (stdGaussian (Angular.Data n p)).real {e |
        |∑ i, PairCount.bit (x i).2 *
          PairCount.bit (predict (Angular.feature ν (Likelihood.signed x z) w + e) u i)| /
          (n:ℝ) < η} ≤ C/n := by
  let η := voteMean (c/2) / 8
  have hη : 0 < η := div_pos (vote_pos (half_pos hc)) (by norm_num)
  refine ⟨η,1/η^2,hη,by positivity,?_⟩
  intro n p ℓ x z _hz hl w u ν hu hν h
  have hn : 0 < n := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at h
    simp at h
    linarith
  have hp : 0 < p := by
    by_contra! hp
    simp only [Nat.eq_zero_of_le_zero hp,Nat.cast_zero,mul_zero,sqrt_zero,div_zero,
      zero_mul] at h
    linarith
  let a := bias z (c/2)
  have ha : 2*η*n ≤ ∑ i, voteMean (a i) := by
    rw [bias_mean]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (vote_pos (half_pos hc)).le)
    unfold η
    exact le_of_eq (by ring)
  let F (e : Angular.Data n p) := fun i => orientation x ⟪w,u⟫ i * Probe.matrix e u i
  have hm : MeasurePreserving F (stdGaussian (Angular.Data n p)) (rowLaw n) :=
    (signed_rows _ (orientation_abs _ _)).comp
      (remove_lp_preserving.comp (projection_preserving hu))
  have hf : MeasurableSet {w | ballots a w < η*n} :=
    measurableSet_lt (measurable_ballots a) measurable_const
  refine le_trans (measureReal_mono ?_ (s₂ := F ⁻¹' {w | ballots a w < η*n}))
    ((hm.measureReal_preimage hf.nullMeasurableSet).le.trans (ballots_low a hn hη ha))
  intro e he
  exact lt_of_le_of_lt (prediction_lower hc h x z hν hn hp e)
    ((div_lt_iff₀ (show 0 < (n:ℝ) by positivity)).mp he)

end GraphClustering.Recovery
end
