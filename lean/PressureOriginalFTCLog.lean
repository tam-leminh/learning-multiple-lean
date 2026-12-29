module

public import PressureOriginalFTC
public import PressureOriginalLog

/-! Apply the deterministic empirical estimate to the logarithm in
the pressure and to the loading and degree statistics of Lemma 25. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest Degree

variable {ℓ n : ℕ} [NeZero ℓ] {P : Population ℓ} {v : Vertex n ℓ} {ε : ℝ}
variable {ν : ℕ → Measure ℝ}

private theorem scale_le_square (k : ℕ) : scale k ≤ (1 + (k:ℝ))^2 := by
  unfold scale
  linarith only [Nat.cast_nonneg (α := ℝ) k]

/-- The first term of the pressure, for arbitrary real field and loading
coefficient. The constant is uniform in the second loading law. -/
theorem Emp.logCosh_error
    (he : Emp P v ε) (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2)
    (hν : ∀ k, IsProbabilityMeasure (ν k)) (hs : ∀ k, supported (ν k)) (h b : ℝ) :
    Summable (fun k => mass P.η k * ∫ z, logCosh (ν k) k h b z ∂given P k) ∧
    |(n:ℝ)⁻¹ * (∑ i, logCosh (ν (Empirical.deg v i)) (Empirical.deg v i) h b (√(v.2 i))) -
      ∑' k, mass P.η k * ∫ z, logCosh (ν k) k h b z ∂given P k| ≤ 8*(h^2+b^2)*ε := by
  let : ∀ k, IsProbabilityMeasure (ν k) := hν
  have hm (k : ℕ) : 8*(h^2+b^2)*scale k ≤ 8*(h^2+b^2)*(1+(k:ℝ))^2 :=
    mul_le_mul_of_nonneg_left (scale_le_square k) (by positivity)
  exact he.discrepancy_given (f := fun k => logCosh (ν k) k h b)
    (g := fun k => deriv (logCosh (ν k) k h b)) hv (by positivity)
    (fun k t _ => (logCosh_hasDerivAt (hs k) k h b t).hasDerivWithinAt)
    (fun k => (logCosh_continuous_deriv (hs k) k h b).continuousOn)
    (fun k => (logCosh_zero_bound (hs k) k h b).trans (hm k))
    (fun k _ ht => (logCosh_deriv_bound (hs k) k h b ht).trans (hm k))

/-- Testing the degree itself controls the discrepancy in total degree. -/
theorem Emp.degree_error (he : Emp P v ε) (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) :
    |(n:ℝ)⁻¹ * (∑ i, (Empirical.deg v i : ℝ)) - P.D| ≤ ε := by
  have ht := (he.discrepancy_given (f := fun k _ => (k:ℝ)) (g := fun _ _ => 0)
    hv zero_le_one (fun k t _ => (hasDerivAt_const t (k:ℝ)).hasDerivWithinAt)
    (fun _ => continuousOn_const)
    (fun k => by rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]
                 exact (scale_ge k).2.1.trans (scale_le_square k))
    (fun k _ _ => by rw [abs_zero]; positivity)).2
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  let := given_prob hδ hη
  have hm : HasSum (fun k => mass P.η k * (k:ℝ)) P.D := by
    rw [← P.mean_eq]
    exact (mass_first_hasSum _).congr_fun fun k => mul_comm _ _
  simpa only [integral_const, probReal_univ, one_smul, hm.tsum_eq, one_mul] using ht

/-- The squared loadings have empirical mean within 4ε of one. -/
theorem Emp.square_error (he : Emp P v ε) (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) :
    |(n:ℝ)⁻¹ * (∑ i, (√(v.2 i))^2) - 1| ≤ 4*ε := by
  have ht := (he.discrepancy_given (f := fun _ z => z^2) (g := fun _ t => 2*t)
    hv (by norm_num : (0:ℝ) ≤ 4)
    (fun _ t _ => by
      apply HasDerivAt.hasDerivWithinAt
      simpa using ((hasDerivAt_id' (t:ℝ)).fun_pow 2))
    (fun _ => by fun_prop)
    (fun k => by simp only [sq, mul_zero, abs_zero]; positivity)
    (fun k t ht => by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
      have hu := ht.2.trans (by norm_num [Real.sqrt_le_iff] : √2 ≤ 2)
      linarith only [hu, (scale_ge k).1.trans (scale_le_square k)])).2
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  have hm := given_laws hδ hη
  have hs : HasSum (fun k => mass P.η k * ∫ z, z^2 ∂given P k) 1 := by
    have he' := P.moments.admissible hδ hη (le_refl |P.τ|) (le_refl _)
    exact (q_sum hδ hη he').congr_fun fun k => congrArg (mass P.η k * ·) (hm.q k)
  rwa [hs.tsum_eq] at ht

end GraphClustering.Pressure.Original
end
