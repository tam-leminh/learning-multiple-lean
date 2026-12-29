module

public import CycleMultiMoment

/-! Uniform logarithmic orders. All Gaussian expectations refer to the
network's shared-replicate law. These implications use grouped sums.
Lemma22 proves the bounds directly from the coordinate hypotheses. -/

@[expose] public section
open Finset MeasureTheory Real Filter Topology
namespace GraphClustering.Cycle.Multi
noncomputable section

variable {K J C₀ : ℝ} {M : ℕ → ℕ} {L : ℕ → ℝ}

private theorem small_rates
    (ha : Tendsto (fun n => cycleError (M n) n (L n) * (log n)^5) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ cycleError (M n) n (L n) ≤ 1 ∧
      27 * (countConstant (4*K*J) * (2*C₀*log n)^5 * cycleError (M n) n (L n)) ≤ 1/2 := by
  have ht := ha.const_mul (27 * countConstant (4*K*J) * (2*C₀)^5)
  rw [mul_zero] at ht
  filter_upwards [ha.eventually_le_const zero_lt_one,
    ht.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)), eventually_gt_atTop 0] with n hv hs hn hn'
  refine ⟨hn', ?_, ?_⟩
  · exact (le_mul_of_one_le_right (by unfold cycleError; positivity)
      (one_le_pow₀ hn)).trans hv
  · convert hs using 1
    ring

def signedSum {I R ι κ : Type*} [Fintype I] [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ)
    (z : R → ι × κ → ℝ) : ℝ :=
  ∑ i, b i * (A i).centered M (z (s i))

/-- Equations (58) and (59), given the finite regrouping and local estimates
through order 2 C₀ log n. Neither tail nor moment estimates are hypotheses. -/
theorem score_tails (hK : 0 ≤ K) (hJ : 0 ≤ J) (hC₀ : 0 < C₀)
    (ha : Tendsto (fun n => cycleError (M n) n (L n) * (log n)^5) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ L n →
      ∀ {I R κ ρ : Type} [Fintype I] [Fintype R] [DecidableEq R]
        [Fintype κ] [DecidableEq κ] [Nonempty κ]
        (A : I → Coordinate (Fin n) κ) (s : I → R) (b : I → ℝ) {v y σ : ℝ},
      Groups ρ A s b (M n) (2*C₀*log n) K J (L n) →
      max 1 (comparisonVar (M n) A s b) ≤ v → |σ| = 1 → 0 ≤ y →
      (y^2 / v ≤ C₀ * log n →
        (Measure.pi (fun _ : R => noise (Fin n × κ))).real
          {z | y ≤ σ * signedSum (M n) A s b z} ≤
            2 * exp (3/2) * exp (-(y^2)/(2*v))) ∧
      (y ≤ C₀ * log n →
        (Measure.pi (fun _ : R => noise (Fin n × κ))).real
          {z | y ≤ σ * signedSum (M n) A s b z} ≤
            2 * exp (3/2) * exp (v/2-y)) := by
  have hc : 0 ≤ 54 * countConstant (4*K*J) := by unfold countConstant; positivity
  filter_upwards [small_rates (K := K) (J := J) (C₀ := C₀) ha,
    score_tails_of_moments hc hC₀ ha] with n hsmall htail
  intro hL I R κ ρ _ _ _ _ _ _ A s b v y σ hg hv hσ hy
  let _ : NeZero n := ⟨hsmall.1.ne'⟩
  let _ : IsProbabilityMeasure (noise (Fin n × κ)) := by unfold noise; infer_instance
  have hm := score_moments hg hL (by simpa using hsmall.2.1) hK hJ
    (by simpa using hsmall.2.2) hv
  rw [Fintype.card_fin] at hm
  exact htail (P := Measure.pi (fun _ : R => noise (Fin n × κ)))
    (S := signedSum (M n) A s b) (by unfold cycleError; positivity)
    (max_le_iff.mp hv).1 hm hσ hy

/-- One score coordinate under its actual entrywise product noise. -/
theorem fluctuation {ι κ ρ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (A : Coordinate ι κ) {j m : ℕ} {l : ℝ} {D : ResidualTerms ρ}
    (hg : RegroupMixed j m (fun _ : Unit => A) (fun _ => ()) (fun _ => 1) D)
    (hd : ResidualBounds D (Fintype.card ι) m (2*j) (2*j) K J l)
    (hj : 0 < j) (hL : 1 ≤ l) (ha : cycleError m (Fintype.card ι) l ≤ 1)
    (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hs : rate K J (2*j) (cycleError m (Fintype.card ι) l) ≤ 1/2) :
    (∫ z, |A.centered m z - weightedScore m A.c A.H (noiseMatrix z)|^(2*j)
        ∂noise (ι × κ)) ≤
      2 * (rate K J (2*j) (cycleError m (Fintype.card ι) l))^j := by
  let _ : IsProbabilityMeasure (noise (ι × κ)) := by unfold noise; infer_instance
  have hf : AEMeasurable (fun z => A.centered m z -
      weightedScore m A.c A.H (noiseMatrix z)) (noise (ι × κ)) := by
    have he := (memLp_weightedScore m A.c A.H A.offset).aemeasurable
    have h0 := (memLp_weightedScore m A.c A.H (0 : Matrix ι κ ℝ)).aemeasurable
    simp only [add_zero] at h0
    exact (he.sub (aemeasurable_const (b := weightedMean m A.c A.level))).sub h0
  have he := integral_comp_eval (μ := fun _ : Unit => noise (ι × κ)) (i := ())
    (f := fun z => |A.centered m z - weightedScore m A.c A.H (noiseMatrix z)|^(2*j))
    (by simpa only [Real.norm_eq_abs] using (hf.norm.pow_const (2*j)).aestronglyMeasurable)
  rw [← he]
  simpa using mixed_moment hg hd hj hL ha hK hJ hs

/-- Uniform version of (57) for all even h = 2j up to C₀ log n. -/
theorem fluctuation_growing (hK : 0 ≤ K) (hJ : 0 ≤ J) (_hC₀ : 0 < C₀)
    (ha : Tendsto (fun n => cycleError (M n) n (L n) * (log n)^5) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ L n →
      ∀ {κ ρ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
        (A : Coordinate (Fin n) κ) (j : ℕ) (D : ResidualTerms ρ),
        0 < j → 2*(j : ℝ) ≤ C₀ * log n →
        RegroupMixed j (M n) (fun _ : Unit => A) (fun _ => ()) (fun _ => 1) D →
        ResidualBounds D n (M n) (2*j) (2*j) K J (L n) →
        (∫ z, |A.centered (M n) z - weightedScore (M n) A.c A.H (noiseMatrix z)|^(2*j)
          ∂noise (Fin n × κ)) ≤ 2 * (rate K J (2*j) (cycleError (M n) n (L n)))^j := by
  filter_upwards [small_rates (K := K) (J := J) (C₀ := C₀) ha] with n hsmall
  intro hL κ ρ _ _ _ A j D hj hlog hg hd
  let _ : NeZero n := ⟨hsmall.1.ne'⟩
  have hr : rate K J (2*j) (cycleError (M n) n (L n)) ≤ 1/2 := by
    have hc : 0 ≤ countConstant (4*K*J) := by unfold countConstant; positivity
    have ha' : 0 ≤ cycleError (M n) n (L n) := by unfold cycleError; positivity
    have hn : 0 ≤ log n := log_nonneg (by exact_mod_cast hsmall.1 : (1 : ℝ) ≤ n)
    apply le_trans _ hsmall.2.2
    unfold rate
    push_cast
    gcongr _ * (_ * ?_^5 * _)
    nlinarith
  simpa only [Fintype.card_fin] using fluctuation A hg (by simpa using hd) hj hL
    (by simpa using hsmall.2.1) hK hJ (by simpa using hr)

end
end GraphClustering.Cycle.Multi
