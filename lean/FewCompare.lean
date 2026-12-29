module

public import FewSeed

/-! Transfer the bound to the unrestricted success probability with an arbitrary common randomization kernel. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {Θ Ω S ι : Type} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Θ} {Q : Measure Ω} {c : Θ → ℝ} {e a u : ℝ}
variable {D : Θ → Set S} {M : Θ → Measure S} {obs : Θ → S → Ω} {K : Θ × Ω → ℝ≥0∞}
variable {R : Type} [MeasurableSpace R]


theorem density_success [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    (hK : Measurable K) (hc : Measurable c) (he : 0 < e)
    (R' : Kernel Ω R) [IsMarkovKernel R'] {f : Ω × R → ℝ} (hf : Measurable f)
    (B : IntervalPartition ι e) :
    (∫⁻ x, ((Q ⊗ₘ R').withDensity (fun w => K (x,w.1)))
      {w | |f w - c x| ≤ e} ∂μ) ≤
        (4 * total Q (B.likelihood μ c K)) ^ (1 / (2:ℝ)) := by
  let F : Θ × (Ω × R) → ℝ≥0∞ := fun u => K (u.1,u.2.1)
  have hm : Measurable F := hK.comp (measurable_fst.prodMk measurable_snd.fst)
  have h := restricted_interval_bound («π» := μ) (Q := Q ⊗ₘ R') B he
    (fun x => (Q ⊗ₘ R').withDensity (fun w => F (x,w))) (fun _ => Set.univ)
    (obs := fun _ => id) (fun _ => measurable_id) hm (fun _ => by simp) hc hf MeasurableSet.univ
  rw [← seed_total hK B c R']
  simpa only [Set.mem_univ,true_and,Set.preimage_id,Set.inter_univ,measure_univ,mul_one,
    total,F] using h

theorem split_success {M : Measure S} [IsProbabilityMeasure M] {D : Set S} (hD : MeasurableSet D)
    {obs : S → Ω} (ho : Measurable obs) (R' : Kernel Ω R) [IsMarkovKernel R']
    {T : Set (Ω × R)} (hT : MeasurableSet T) :
    (M.map obs ⊗ₘ R') T ≤ (((M.restrict D).map obs) ⊗ₘ R') T + M Dᶜ := by
  rw [Measure.compProd_apply hT,Measure.compProd_apply hT,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hT) ho,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hT) ho,← lintegral_add_compl _ hD]
  refine add_le_add le_rfl ?_
  exact (lintegral_mono (g := fun _ => (1:ℝ≥0∞)) (fun _ => prob_le_one)).trans (by simp)

def penalty (a u : ℝ) : ℝ≥0∞ :=
  (4 * ENNReal.ofReal u) ^ (1 / (2:ℝ)) + ENNReal.ofReal a

theorem estimator_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    [∀ x, IsProbabilityMeasure (M x)] (hD : ∀ x, MeasurableSet (D x))
    (ho : ∀ x, Measurable (obs x)) (hK : Measurable K) (hc : Measurable c) (he : 0 < e)
    (hl : ∀ᵐ x ∂μ, ((M x).restrict (D x)).map (obs x) = Q.withDensity (fun o => K (x,o)))
    (hm : Measurable fun x => M x (D x)ᶜ) (ha : (∫⁻ x, M x (D x)ᶜ ∂μ) ≤ ENNReal.ofReal a)
    (B : IntervalPartition ι e) (hu : total Q (B.likelihood μ c K) ≤ ENNReal.ofReal u)
    (R' : Kernel Ω R) [IsMarkovKernel R'] {f : Ω × R → ℝ} (hf : Measurable f) :
    (∫⁻ x, ((M x).map (obs x) ⊗ₘ R') {w | |f w - c x| ≤ e} ∂μ) ≤ penalty a u := by
  let U := fun x => ((Q ⊗ₘ R').withDensity (fun w => K (x,w.1))) {w | |f w - c x| ≤ e}
  have hU : (∫⁻ x, U x ∂μ) ≤ (4 * ENNReal.ofReal u) ^ (1 / (2:ℝ)) :=
    (density_success hK hc he R' hf B).trans
      (ENNReal.rpow_le_rpow (mul_le_mul_right hu _) (by norm_num))
  refine le_trans (lintegral_mono_ae (g := fun x => U x + M x (D x)ᶜ) ?_)
    ((lintegral_add_right U hm).le.trans (add_le_add hU ha))
  filter_upwards [hl] with x hx
  have hT : MeasurableSet {w | |f w - c x| ≤ e} :=
    measurableSet_le (continuous_abs.measurable.comp (hf.sub_const _)) measurable_const
  have h := split_success (M := M x) (hD x) (ho x) R' hT
  have hKx : Measurable fun o => K (x,o) := hK.comp (measurable_const.prodMk measurable_id)
  rw [hx,Measure.withDensity_compProd hKx] at h
  exact h

theorem penalty_limit {a u : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 (2*ξ)))
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => penalty (a n) (u n)) atTop (𝓝 (ENNReal.ofReal (2*ξ))) := by
  have hv := (ENNReal.continuous_rpow_const (y := 1/(2:ℝ))).continuousAt.tendsto.comp
    (ENNReal.Tendsto.const_mul (a := 4) (ENNReal.tendsto_ofReal hu) (Or.inr (by norm_num)))
  have hh := hv.add (ENNReal.tendsto_ofReal ha)
  simpa [Function.comp_def,penalty,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using hh

end GraphClustering.Few
end
