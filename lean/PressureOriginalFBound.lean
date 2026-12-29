module

public import PressureOriginalF
public import PressureOriginalMaxDeriv

/-! Original angular argument, Steps 4 and 5. Integrate the two loading
laws at fixed degree before taking the mixed Poisson average. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {k : ℕ} {h b ρ γ : ℝ} {ℓ : ℕ}
  {η : Param ℓ} {e e' : Triple ℓ} {μ ν : ℕ → Measure ℝ}

variable {δ T τ B a : ℝ}

theorem abs_load (hm : Laws η e μ) (hn : Laws η e' ν) (k : ℕ) (h b : ℝ) :
    (∫ z, logCosh (ν k) k h b z ∂μ k) ≤ (∫ z, logCosh (ν k) k |h| |b| z ∂μ k) := by
  have := hn.prob k
  have := hm.prob k
  have hi (x y : ℝ) : Integrable (logCosh (ν k) k x y) (μ k) :=
    loading_integrable (hm.bounds k) (continuous_iff_continuousAt.mpr fun z =>
      (logCosh_hasDerivAt (hn.bounds k) k x y z).continuousAt)
  apply integral_mono_ae (hi h b) (hi |h| |b|)
  filter_upwards [hm.bounds k] with z hz
  apply Real.log_le_log (zero_lt_one.trans_le (cosh_integral_one (hn.bounds k) k h b z))
  apply integral_mono_ae (loading_integrable (hn.bounds k) (by fun_prop))
    (loading_integrable (hn.bounds k) (by fun_prop))
  filter_upwards [hn.bounds k] with y hy
  have hz' := hz.1
  have hy' := hy.1
  have mono {x y : ℝ} (hl : |x| ≤ y) : cosh x ≤ cosh y := by
    have h₁ : 0 ≤ sinh ((y+x)/2) := by
      rw [Real.sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hl).1]))) (by norm_num)
    have h₂ : 0 ≤ sinh ((y-x)/2) := by
      rw [Real.sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hl).2]))) (by norm_num)
    have h₃ := Real.cosh_add ((y+x)/2) ((y-x)/2)
    have h₄ := Real.cosh_sub ((y+x)/2) ((y-x)/2)
    rw [show (y+x)/2+(y-x)/2=y by ring] at h₃
    rw [show (y+x)/2-(y-x)/2=x by ring] at h₄
    linarith only [h₃,h₄,mul_nonneg h₁ h₂]
  apply mono
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg hz',abs_of_nonneg hy',Nat.abs_cast,le_refl]

/-- The two-law pressure bound at the stationary point, including negative fields. -/
theorem F_bound [NeZero ℓ] (hd : 0 < δ) (hη : InBox δ T η)
    (he : Admissible η τ B e) (he' : Admissible η τ B e')
    (hm : Laws η e μ) (hn : Laws η e' ν) (hp : LoadingPair μ ν |b| γ)
    (H : Law (mass η) (crossR η e e') a) (ht : e.2.2 * e'.2.2 = ρ)
    (ha : a = mean η * ρ * endpointProduct η e e' ^ 2 / (1 - cg η * ρ))
    (hr : 0 < ρ) (hg : cg η * ρ < 1) (hj : 0 < endpointProduct η e e') :
    F η μ ν ρ h b ≤ rawProduct η e e' * b^2/2 -
      a/2 * (|b| - mu (mass η) (crossR η e e') a |h|)^2 := by
  obtain ⟨hs,hp'⟩ := field_le_P hd hη he he' hm hn hp H ht ha (abs_nonneg h) (abs_nonneg b)
  have A : Moments (mass η) (crossR η e e') (mean η) ρ a (cg η) (endpointProduct η e e') :=
    ⟨hr, mean_pos hd hη, hj, (mass_first_hasSum η).congr_fun (fun k => mul_comm _ _),
      (mass_second_hasSum hd hη).congr_fun (fun k => mul_comm _ _),
      endpoint_sum hd hη he he', hg, ha⟩
  have hmax := H.max_square_jensen A (abs_nonneg h) (abs_nonneg b)
  have hf (k : ℕ) : (logCosh (ν k) k |h| |b|) =
      fun z => log (site (ν k) k (tanh |h|) |b| z) + k * log (cosh |h|) := by
    have := hn.prob k
    exact funext (logCosh_site (hn.bounds k) k |h| |b|)
  have hs' : Summable (fun k => mass η k * ∫ z, logCosh (ν k) k |h| |b| z ∂μ k) := by
    simp only [hf]
    exact hs
  have hm' (k : ℕ) := mul_le_mul_of_nonneg_left (abs_load hm hn k h b) (H.nonneg k)
  have hfs : Summable (fun k => mass η k * ∫ z, logCosh (ν k) k h b z ∂μ k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (H.nonneg k) ?_) hm' hs'
    have := hn.prob k
    exact integral_nonneg fun z => Real.log_nonneg (cosh_integral_one (hn.bounds k) k h b z)
  have hsinh : sinh |h| ^ 2 = sinh h ^ 2 := by
    rcases le_total 0 h with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,Real.sinh_neg,neg_sq]
  have hle : F η μ ν ρ h b ≤ F η μ ν ρ |h| |b| := by
    rw [F,F,hsinh]
    exact sub_le_sub (hfs.tsum_le_tsum hm' hs') le_rfl
  rw [field_eq hn μ ρ |h| |b|] at hle
  rw [sq_abs] at hp'
  linarith only [hle,hp',hmax]

end GraphClustering.Pressure.Original
end
