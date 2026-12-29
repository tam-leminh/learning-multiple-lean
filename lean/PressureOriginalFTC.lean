module

public import PressureOriginalFTCBase
public import PressureOriginalEmpMeas
public import PressurePosterior

/-! Lemma 25, Step 1. The empirical event controls every family of
loading functions with quadratically bounded values at zero and derivatives. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest Degree FTC

variable {ℓ n : ℕ} {P : Population ℓ} {v : Vertex n ℓ} {ε A : ℝ} {f g : ℕ → ℝ → ℝ}

/-- A common bound on a single value at zero and its derivative controls one degree. -/
theorem FTC.per_degree (P : Population ℓ) (k : ℕ)
    (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) (√2), HasDerivWithinAt (f k) (g k t) (Set.Icc 0 (√2)) t)
    (hc : ContinuousOn (g k) (Set.Icc (0:ℝ) (√2)))
    (h0 : |f k 0| ≤ A) (hg : ∀ t ∈ Set.Icc (0:ℝ) (√2), |g k t| ≤ A) :
    |(n:ℝ)⁻¹ * sample v k (f k) - population P k (f k)| ≤
      A * (|U P v k 0| + ∫ t in Set.Ioc (0:ℝ) (√2), |U P v k t|) := by
  rw [integral_identity hv hd hc, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
  · rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((U_integrable P v k).abs.const_mul A) ?_)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc (0:ℝ) (√2)) measurableSet_Ioc]
      with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg t (Set.Ioc_subset_Icc_self ht)) (abs_nonneg _)

private theorem sample_sum (v : Vertex n ℓ) (f : ℕ → ℝ → ℝ) :
    HasSum (fun k => sample v k (f k)) (∑ i, f (Empirical.deg v i) (√(v.2 i))) := by
  refine (hasSum_sum (s := univ) fun i _ =>
    hasSum_ite_eq' (Empirical.deg v i) (f (Empirical.deg v i) (√(v.2 i)))).congr_fun ?_
  intro k
  refine sum_congr rfl fun i _ => ?_
  by_cases he : Empirical.deg v i = k <;> simp [he]

/-- The degree-by-degree errors are absolutely summable. The population
average converges as well, since the empirical average has finite support. -/
theorem Emp.discrepancy_sum
    (he : Emp P v ε) (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) (hA : 0 ≤ A)
    (hd : ∀ k t, t ∈ Set.Icc (0:ℝ) (√2) → HasDerivWithinAt (f k) (g k t) (Set.Icc 0 (√2)) t)
    (hc : ∀ k, ContinuousOn (g k) (Set.Icc (0:ℝ) (√2)))
    (h0 : ∀ k, |f k 0| ≤ A * (1+(k:ℝ))^2)
    (hg : ∀ k t, t ∈ Set.Icc (0:ℝ) (√2) → |g k t| ≤ A * (1+(k:ℝ))^2) :
    Summable (fun k => population P k (f k)) ∧
    |(n:ℝ)⁻¹ * (∑ i, f (Empirical.deg v i) (√(v.2 i))) -
      ∑' k, population P k (f k)| ≤ A * ε := by
  let D (k : ℕ) := (n:ℝ)⁻¹ * sample v k (f k) - population P k (f k)
  have hd' (s : Finset ℕ) : ∑ k ∈ s, |D k| ≤ A * ε := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he s) hA)
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact per_degree P k hv (hd k) (hc k) (h0 k) (hg k)
  have hs := summable_of_sum_le (fun k => abs_nonneg (D k)) hd'
  have hD : Summable D := summable_abs_iff.mp hs
  have hm := (sample_sum v f).mul_left ((n:ℝ)⁻¹)
  have hp : HasSum (fun k => population P k (f k))
      ((n:ℝ)⁻¹ * (∑ i, f (Empirical.deg v i) (√(v.2 i))) - ∑' k, D k) :=
    (hm.sub hD.hasSum).congr_fun fun k => by simp only [D, sub_sub_cancel]
  refine ⟨hp.summable, ?_⟩
  rw [hp.tsum_eq, sub_sub_cancel]
  exact (abs_le.mpr ⟨neg_le.mp (hasSum_le (fun k => neg_le_abs (D k)) hD.hasSum.neg hs.hasSum),
    hasSum_le (fun k => le_abs_self (D k)) hD.hasSum hs.hasSum⟩).trans (hs.tsum_le_of_sum_le hd')

/-- Discrepancy from the population average under the Poisson mixture. -/
theorem Emp.discrepancy
    (he : Emp P v ε) (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) (hA : 0 ≤ A)
    (hd : ∀ k t, t ∈ Set.Icc (0:ℝ) (√2) → HasDerivWithinAt (f k) (g k t) (Set.Icc 0 (√2)) t)
    (hc : ∀ k, ContinuousOn (g k) (Set.Icc (0:ℝ) (√2)))
    (h0 : ∀ k, |f k 0| ≤ A * (1+(k:ℝ))^2)
    (hg : ∀ k t, t ∈ Set.Icc (0:ℝ) (√2) → |g k t| ≤ A * (1+(k:ℝ))^2) :
    |(n:ℝ)⁻¹ * (∑ i, f (Empirical.deg v i) (√(v.2 i))) -
      ∑' k, ∑ a, P.η.1 a * Degree.phi (P.η.2 a) k * ∫ b, f k (√b) ∂P.b a| ≤ A * ε :=
  (he.discrepancy_sum hv hA hd hc h0 hg).2

variable [NeZero ℓ]

/-- The conditional version only needs continuity on the loading interval.
Projection gives a globally continuous extension for the integral identity. -/
theorem FTC.population_eq (P : Population ℓ) (k : ℕ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (0:ℝ) (√2))) :
    population P k u = mass P.η k * (∫ z, u z ∂given P k) := by
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  have h₀ := Real.sqrt_nonneg 2
  let F (x : ℝ) := u (Set.projIcc _ _ h₀ x)
  have hc : Continuous F := hu.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun x => (Set.projIcc _ _ h₀ x).property
  have he (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (√2)) : u x = F x := by
    simp only [F, Set.projIcc_of_mem h₀ hx]
  rw [integral_congr_ae ((given_support P k).mono he), integral_given hδ hη k hc]
  rw [population, ← mass_mul_avg hδ hη (fun a => ∫ b, u (√b) ∂P.b a) k, Degree.avg]
  congr 1
  exact sum_congr rfl fun a _ => congrArg (posterior P.η k a * ·)
    (integral_congr_ae ((P.support a).mono fun _ hb =>
      he _ ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hb.2⟩))

/-- The same bound in terms of the conditional loading at each degree. -/
theorem Emp.discrepancy_given
    (he : Emp P v ε) (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) (hA : 0 ≤ A)
    (hd : ∀ k t, t ∈ Set.Icc (0:ℝ) (√2) → HasDerivWithinAt (f k) (g k t) (Set.Icc 0 (√2)) t)
    (hc : ∀ k, ContinuousOn (g k) (Set.Icc (0:ℝ) (√2)))
    (h0 : ∀ k, |f k 0| ≤ A * (1+(k:ℝ))^2)
    (hg : ∀ k t, t ∈ Set.Icc (0:ℝ) (√2) → |g k t| ≤ A * (1+(k:ℝ))^2) :
    Summable (fun k => mass P.η k * ∫ z, f k z ∂given P k) ∧
    |(n:ℝ)⁻¹ * (∑ i, f (Empirical.deg v i) (√(v.2 i))) -
      ∑' k, mass P.η k * ∫ z, f k z ∂given P k| ≤ A * ε := by
  have hs := he.discrepancy_sum hv hA hd hc h0 hg
  have hf (k : ℕ) : ContinuousOn (f k) (Set.Icc (0:ℝ) (√2)) :=
    fun t ht => (hd k t ht).continuousWithinAt
  simpa only [fun k => FTC.population_eq P k (hf k)] using hs

end GraphClustering.Pressure.Original
end
