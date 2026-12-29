module
public import PressureOriginalEmp

/-! The empirical restriction as an ordinary summable series and the
second moment of the entire series under the original law. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest Filter
open scoped ENNReal Topology

variable {ℓ n : ℕ} {P : Population ℓ} {R K : ℝ}

def discrepancy (P : Population ℓ) (v : Vertex n ℓ) : ℝ :=
  ∑' k : ℕ, (1 + (k : ℝ))^2 * thresholdAbs P v k

private theorem above_max [NeZero ℓ] (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ)
    (hk : ∀ i, Empirical.deg v i ≠ k) :
    thresholdAbs P v k ≤ 3 * Degree.mass P.η k := by
  obtain ⟨δ,B,hδ,hη,_⟩ := P.common_box P
  have hm := (Degree.mass_pos hδ hη k).le
  have hu (t : ℝ) : |U P v k t| ≤ Degree.mass P.η k := by
    rw [U_eq_gap]
    simp only [gap, ite_eq_right (hk _), sum_const_zero, mul_zero, zero_sub, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    have hp := mul_pos (hδ.trans_le (hη.weight a)) (Degree.phi_pos (hδ.trans_le (hη.rate a)) k)
    rw [abs_mul, abs_of_pos hp]
    apply mul_le_of_le_one_right hp.le
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun b => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]; unfold threshold; split <;> norm_num
    · simp
  have ht := integral_mono (U_integrable P v k).abs (integrable_const _) hu
  rw [integral_const, smul_eq_mul] at ht
  change (∫ t, |U P v k t| ∂window) ≤ window.real Set.univ * Degree.mass P.η k at ht
  rw [thresholdAbs]
  linarith only [hu 0, ht, mul_le_mul_of_nonneg_right window_bound hm]

theorem discrepancy_summable [NeZero ℓ] (P : Population ℓ) (v : Vertex n ℓ) :
    Summable (fun k : ℕ => (1 + (k : ℝ))^2 * thresholdAbs P v k) := by
  obtain ⟨δ,B,hδ,hη,_⟩ := P.common_box P
  have hs := ((Degree.mass_hasSum hη).add (Degree.mass_second_hasSum hδ hη)).mul_left 6
  refine hs.summable.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (univ.sup (Empirical.deg v))] with k hk
  have hmax (i : Fin n) : Empirical.deg v i ≠ k :=
    (lt_of_le_of_lt (le_sup (f := Empirical.deg v) (mem_univ i)) hk).ne
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (thresholdAbs_nn _ _ _))]
  have hp := (Degree.mass_pos hδ hη k).le
  have hw : (1+(k:ℝ))^2 ≤ 2*(1+(k:ℝ)^2) := by nlinarith [sq_nonneg ((k:ℝ)-1)]
  exact (mul_le_mul hw (above_max P v k hmax) (thresholdAbs_nn _ _ _) (by positivity)).trans_eq
    (by ring)

theorem Emp_iff_discrepancy [NeZero ℓ] (P : Population ℓ) (v : Vertex n ℓ) (ε : ℝ) :
    Emp P v ε ↔ discrepancy P v ≤ ε := by
  rw [Emp_iff]
  have hn (k : ℕ) : 0 ≤ (1+(k:ℝ))^2 * thresholdAbs P v k :=
    mul_nonneg (sq_nonneg _) (thresholdAbs_nn _ _ _)
  exact ⟨fun h => Real.tsum_le_of_sum_le hn h, fun h S =>
    ((discrepancy_summable P v).sum_le_tsum S (fun i _ => hn i)).trans h⟩

theorem discrepancy_measurable (P : Population ℓ) (n : ℕ) :
    Measurable (discrepancy (n := n) P) := by
  unfold discrepancy
  exact Measurable.tsum fun k => (thresholdAbs_meas P n k).const_mul _

/-- Fatou's lemma transfers the cutoff-independent estimate to the full
random series. In particular its square is integrable. -/
theorem discrepancy_second [NeZero ℓ] (h : Empirical.Regime P n R) :
    Integrable (fun v => discrepancy P v ^ 2) (Empirical.law P n) ∧
      (∫ v, discrepancy P v ^ 2 ∂Empirical.law P n) ≤ empRisk R / n := by
  let F (m : ℕ) (v : Vertex n ℓ) := ENNReal.ofReal (empPart P (range m) v ^ 2)
  have hm (m : ℕ) : Measurable (F m) :=
    ((empPart_meas P n (range m)).pow_const 2).ennreal_ofReal
  have ht (v : Vertex n ℓ) : liminf (fun m => F m v) atTop =
      ENNReal.ofReal (discrepancy P v ^ 2) :=
    (ENNReal.tendsto_ofReal ((discrepancy_summable P v).tendsto_sum_tsum_nat.pow 2)).liminf_eq
  have hi (m : ℕ) :
      (∫⁻ v, F m v ∂Empirical.law P n) ≤ ENNReal.ofReal (empRisk R / n) := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (empPart_integrable_sq h (range m))
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (empPart_second h _)
  have hu := lintegral_liminf_le (μ := Empirical.law P n) (u := atTop) hm
  simp_rw [ht] at hu
  have hb := hu.trans (liminf_le_of_frequently_le (Eventually.of_forall hi).frequently)
  have hd := ((discrepancy_measurable P n).pow_const 2).aestronglyMeasurable
    (μ := Empirical.law P n)
  have hn : 0 ≤ᵐ[Empirical.law P n] (fun v => discrepancy P v ^ 2) :=
    ae_of_all _ fun v => sq_nonneg _
  refine ⟨⟨hd,(hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hd]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (empRisk_pos h.valid.big).le (Nat.cast_nonneg _)))

theorem discrepancy_tail [NeZero ℓ] (h : Empirical.Regime P n R) {ε : ℝ} (hε : 0 < ε) :
    Empirical.law P n {v | ε < discrepancy P v} ≤ ENNReal.ofReal (empRisk R / (n * ε^2)) := by
  simpa only [Emp_iff_discrepancy, not_le] using Emp_tail h hε

end GraphClustering.Pressure.Original
end
