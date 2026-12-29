module

public import SpikeNoiseOperator
public import SpikeGaussian

/-! The weighted Gaussian operator norm bound, uniform over all diagonal data satisfying the moment caps. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.Spike

open GraphClustering.Probe InnerProductSpace ContinuousLinearMap

variable {n p : ℕ} {ι : Type} [Fintype ι] {s L ε t : ℝ}

theorem comparison_tail (hL : 1 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (p:ℝ) ≤ L*n → ∀ (s : ℝ) (C : Op n),
      0 < s → s⁻¹ ≤ L → Sym C → ‖C‖ ≤ L →
      ((stdGaussian (E p)).prod (stdGaussian (E n))).real
        (comparison C p s √((p:ℝ)/s + tr C + ε*n)) ≤ 1/(n:ℝ)^4 + 1/(n:ℝ)^4 := by
  have hL' := zero_lt_one.trans_le hL
  filter_upwards [gaussian_norm_tail hL (show 0 < ε/(2*L) by positivity),
    gaussian_quadratic_tail hL (half_pos he)] with n h₁ h₂ p hp s C hs hs' hC hC'
  let S := {g : E p | ε/(2*L)*n < |‖g‖^2-(p:ℝ)|}
  let T := {z : E n | ε/2*n < |⟪z,C z⟫ - tr C|}
  have hm : MeasurableSet S := by unfold S; measurability
  have hm' : MeasurableSet T := by unfold T; measurability
  let μ := (stdGaussian (E p)).prod (stdGaussian (E n))
  have ht : (stdGaussian (E n)).real T ≤ 1/(n:ℝ)^4 := by
    simpa [T] using h₂ n (le_mul_of_one_le_left (Nat.cast_nonneg _) hL) C 0 hC hC'
      (by simp; positivity)
  have hfst : MeasurePreserving Prod.fst μ (stdGaussian (E p)) := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd μ (stdGaussian (E n)) := measurePreserving_snd
  refine (measureReal_mono (μ := μ) (s₂ := (Prod.fst ⁻¹' S) ∪ (Prod.snd ⁻¹' T)) ?_).trans
    ((measureReal_union_le _ _).trans ?_)
  · rintro ⟨g,z⟩ hz
    change √((p:ℝ)/s + tr C + ε*n) < √(‖g‖^2/s + ⟪z,C z⟫) at hz
    change g ∈ S ∨ z ∈ T
    by_contra! h
    have hg : ‖g‖^2-(p:ℝ) ≤ ε/(2*L)*n :=
      (le_abs_self _).trans (le_of_not_gt h.1)
    have hu : ⟪z,C z⟫ - tr C ≤ ε/2*n :=
      (le_abs_self _).trans (le_of_not_gt h.2)
    have ha : (‖g‖^2-(p:ℝ)) * s⁻¹ ≤ ε/2*n := by
      refine (mul_le_mul hg hs' (by positivity) (by positivity)).trans_eq ?_
      field_simp
    apply (not_le_of_gt hz)
    apply Real.sqrt_le_sqrt
    simp only [div_eq_mul_inv]
    linarith only [ha,hu]
  rw [hfst.measureReal_preimage hm.nullMeasurableSet,hsnd.measureReal_preimage hm'.nullMeasurableSet]
  exact add_le_add (h₁ p hp) ht

theorem scaled_bad {J : Op n} (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) (G : Mat (Fin n) (Fin p))
    (h : q / n < ‖(√(n:ℝ))⁻¹ • (J.comp G)‖^2) :
    √q < ‖J.comp G‖ := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,sq_sqrt (by positivity)] at h
  have hpos : 0 < (n:ℝ) := by positivity
  rw [Real.sqrt_lt hq (norm_nonneg _)]
  field_simp at h
  exact h

theorem noise_error (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * (1/(n:ℝ)^4 + 1/(n:ℝ)^4) ≤ ε := by
  have h : Tendsto (fun n : ℕ => 1/(n:ℝ)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h' := (h.add h).const_mul (2:ℝ)
  rw [zero_add,mul_zero] at h'
  exact h'.eventually_le_const he

theorem weighted_noise_tail {L ε : ℝ} (hL : 1 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → (p:ℝ) ≤ L*n →
      ∀ (b : OrthonormalBasis (Fin n) ℝ (E n)) (s : ℝ) (C J : Op n) (c : Fin n → ℝ),
      0 < s → s⁻¹ ≤ L → (∀ i, 0 ≤ c i) → (∀ i, c i ≤ L) → Diagonal C b c →
        Diagonal J b (fun i => √(c i/(1+s*c i))) →
        (noise (Fin n) (Fin p)).real
          {G | (p:ℝ)/n/s + tr C/n + ε < ‖(√(n:ℝ))⁻¹ • (J.comp G)‖^2} ≤ ε := by
  filter_upwards [comparison_tail hL he,noise_error he,eventually_gt_atTop 0]
    with n htail herr hn p _ hp b s C J c hs hs' hc hc' hC hJ
  have hc0 : 0 ≤ tr C := by
    rw [hC.trace]
    exact sum_nonneg fun i _ => hc i
  have hop : ‖C‖ ≤ L := hC.opBound (zero_le_one.trans hL) fun i => by
    rw [abs_of_nonneg (hc i)]
    exact hc' i
  let q := (p:ℝ)/s + tr C + ε*n
  have hq : 0 ≤ q := by unfold q; positivity
  refine le_trans (measureReal_mono ?_) ((op_norm_compare b hs hc hC hJ
    (sqrt_nonneg q)).trans ((mul_le_mul_of_nonneg_left
      (htail p hp s C hs hs' hC.sym hop) zero_le_two).trans herr))
  intro G hG
  apply scaled_bad hn hq G
  have h : q/n = (p:ℝ)/n/s + tr C/n + ε := by
    unfold q
    field_simp
  rw [h]
  exact hG

end GraphClustering.Spike
end
