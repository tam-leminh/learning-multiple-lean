module

public import PathMatrixControl
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Appendix N, Step 6. Deterministic scales and transfer to a grid point
chosen from the graph. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace GraphClustering.Path
noncomputable section

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- The error introduced by the degree fit is smaller than the retained rate. -/
theorem fit_rate :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log n / n) / scale n) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h1
  have hl := Real.log_nonneg h1
  simp only [Function.comp_apply, scale, Real.rpow_neg hp.le, div_inv_eq_mul]
  rw [Real.sqrt_div hl, Real.sqrt_div hl, Real.sqrt_eq_rpow (n : ℝ),
    Real.sqrt_eq_rpow ((n : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hp.le,
    show (1 / 3 : ℝ) * (1 / 2) = 1 / 2 - 1 / 3 by norm_num, Real.rpow_sub hp]
  field_simp

theorem scale_tendsto_zero : Tendsto scale atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop

/-- The two size conditions used in the deterministic normalization then hold
for every sufficiently large n, uniformly for fixed coefficients. -/
theorem fit_eventually {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * Real.sqrt (Real.log n / n) ≤ C * scale n ∧
      C * scale n ≤ δ ^ 2 := by
  have h := fit_rate.const_mul A
  have h' := scale_tendsto_zero.const_mul C
  rw [mul_zero] at h h'
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds hC),
    h'.eventually (gt_mem_nhds (by positivity : 0 < δ ^ 2))] with n hn hs ht
  rw [← mul_div_assoc] at hs
  exact ⟨((div_lt_iff₀ (by unfold scale; positivity : 0 < scale n)).mp hs).le, ht.le⟩

/-- Cauchy–Schwarz for any event with the full second moment on the right. -/
theorem restricted_likelihood {Q : Measure Ω} [IsFiniteMeasure Q] {L : Ω → ℝ}
    (hl : Integrable L Q) (h₂ : Integrable (fun x => L x ^ 2) Q) (E : Set Ω) :
    (∫ x in E, L x ∂Q) ^ 2 ≤ Q.real E * ∫ x, L x ^ 2 ∂Q := by
  rcases (measureReal_nonneg (μ := Q) (s := E)).eq_or_lt with h | h
  · have h0 : Q E = 0 := (measureReal_eq_zero_iff (by finiteness)).mp h.symm
    rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure, ← h]
    simp
  let a := (∫ x in E, L x ∂Q) / Q.real E
  have hlin : 2 * a * (∫ x in E, L x ∂Q) ≤ Q.real E * a ^ 2 + ∫ x, L x ^ 2 ∂Q := by
    calc
      _ = ∫ x in E, 2 * a * L x ∂Q := (integral_const_mul _ _).symm
      _ ≤ ∫ x in E, a ^ 2 + L x ^ 2 ∂Q := by
        apply integral_mono (hl.integrableOn.const_mul _) ((integrable_const _).add h₂.integrableOn)
        intro x
        change 2 * a * L x ≤ a ^ 2 + L x ^ 2
        linarith only [sq_nonneg (a - L x)]
      _ ≤ _ := by
        rw [integral_add (integrable_const _) h₂.integrableOn, setIntegral_const, smul_eq_mul]
        exact add_le_add_right (setIntegral_le_integral h₂
          (Eventually.of_forall fun x => sq_nonneg (L x))) _
  unfold a at hlin
  field_simp at hlin
  linarith only [hlin]

/-- At each fixed grid point i, Q i is the comparison law using that point
for both generation and auxiliary draws. The density for changing the
generation law is L i. The identity on {fit = i} allows arbitrary dependence
of the selected point on the same graph. -/
theorem fitted_grid_bound {P : Measure Ω} [IsProbabilityMeasure P]
    (grid : Finset α) (fit : Ω → α) (bad : α → Set Ω)
    (Q : α → Measure Ω) [∀ i, IsProbabilityMeasure (Q i)] (L : α → Ω → ℝ)
    {a b c : ℝ} (hb : 0 ≤ b)
    (hfit : P.real {x | fit x ∉ grid} ≤ a)
    (hchange : ∀ i ∈ grid, P.real ({x | fit x = i} ∩ bad i) =
      ∫ x in {x | fit x = i} ∩ bad i, L i x ∂Q i)
    (hint : ∀ i ∈ grid, Integrable (L i) (Q i))
    (hint₂ : ∀ i ∈ grid, Integrable (fun x => L i x ^ 2) (Q i))
    (hbad : ∀ i ∈ grid, (Q i).real (bad i) ≤ b)
    (h₂ : ∀ i ∈ grid, (∫ x, L i x ^ 2 ∂Q i) ≤ c) :
    P.real {x | x ∈ bad (fit x)} ≤ a + grid.card * Real.sqrt (b * c) := by
  let E : α → Set Ω := fun i => {x | fit x = i} ∩ bad i
  have he (i : α) (hi : i ∈ grid) : P.real (E i) ≤ Real.sqrt (b * c) := by
    unfold E
    rw [hchange i hi]
    apply Real.le_sqrt_of_sq_le
    apply (restricted_likelihood (hint i hi) (hint₂ i hi) (E i)).trans
    exact mul_le_mul ((measureReal_mono Set.inter_subset_right).trans (hbad i hi))
      (h₂ i hi) (integral_nonneg fun _ => sq_nonneg _) hb
  have hsub : {x | x ∈ bad (fit x)} ⊆ {x | fit x ∉ grid} ∪ ⋃ i ∈ grid, E i := by
    intro x hx
    by_cases h : fit x ∈ grid
    · exact Or.inr (mem_iUnion.mpr ⟨fit x, mem_iUnion.mpr ⟨h, rfl, hx⟩⟩)
    · exact Or.inl h
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add hfit
  apply (measureReal_biUnion_finset_le grid E).trans
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul grid (fun i => P.real (E i)) _ he

/-- The exponent calculation following (47), valid for real exponents.
Set d = 2ℓ − 1 for the grid in Lemma 17. -/
theorem grid_rate {n a b c d M H k : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hsize : (N : ℝ) ≤ c * n ^ d)
    (hH : k + 2 * (M + d) ≤ H) :
    a * n ^ (-M) + N * Real.sqrt (b * n ^ (-H) * n ^ k) ≤
      (a + c * Real.sqrt b) * n ^ (-M) := by
  have hp := zero_lt_one.trans_le hn
  rw [add_mul]
  apply add_le_add le_rfl
  rw [mul_assoc b, ← Real.rpow_add hp, Real.sqrt_mul hb, Real.sqrt_eq_rpow (n ^ _),
    ← Real.rpow_mul hp.le]
  refine (mul_le_mul_of_nonneg_right hsize (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)

end
end GraphClustering.Path

