module

public import PathSamplerDelete
public import PathMatrixMeasurable

/-! Appendix N. The same-graph fitted estimate from the five truncated
means and the individual deletion moments for the explicit sampler. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis
open MeasureTheory Filter Real Degree

variable {ℓ : ℕ} {ι : Type*} [NeZero ℓ] {δ R : ℝ}

/-- One fit works for every requested failure exponent. The moment
order b can be chosen before the loss and profile constants, and the
sample-size threshold before the generating law and candidates. -/
theorem fitted_paths_of_blocks {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n)) ∧
      ∀ (t m : ℝ), t < 1 → 0 < m → ∃ (C : ℝ) (b : ℕ), 0 < C ∧ 0 < b ∧
      ∀ (K d c D W B B₂ : ℝ), 0 ≤ K → 0 < d → 0 ≤ c → 0 ≤ D → 0 ≤ W →
      0 < B₂ → B₂ < 1 →
      ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ t → ∀ (η : Param ℓ), η ∈ S →
      ∀ (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
        (s : Param ℓ → Candidate) (e : Param ℓ → ι → Candidate) (L : ℕ) (ν lam : ℝ),
      (1 < L → 1 < (n:ℝ) * B₂^(3*(L-1))) →
      0 < ‖vector η (s η)‖ → ‖vector η (s η)‖ ≤ D + 1 →
      0 ≤ ν → ν ≤ D + 1 → ν * ‖vector η (s η)‖ = √lam →
      (∀ θ ∈ S, paramDistance θ η ≤ C * √(log n / n) →
        (∀ i, 2 * d ≤ ‖vector θ (e θ i)‖) ∧
        0 < ‖vector θ (s θ)‖ ∧
        ‖vector θ (s θ) - vector η (s η)‖ ≤ K * paramDistance θ η ∧
        MeanBounds n θ τ Q L (s θ) (e θ) D c ∧
        ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ i, Bounded t₀ B (e θ i)) ∧
          ∀ z ∈ orders, LossBounds n θ τ Q z.1 z.2 (degreeCutoff n) L t₀ b W) →
      let θ := fun g : Graph n => fit n (histogram ℓ g)
      Expect (fittedMass η τ θ) (fun x g h =>
        failure Q (mixedEvent η (θ g) L (s η) (e (θ g)) ν lam (D+1) d (1+c)) x g h) ≤
        (C + A * √95) * (n : ℝ) ^ (-m) := by
  obtain ⟨A,fit,hA,hmeas,hfit⟩ := fitted_paths_uniform (ι := ι) hδ hR hbox hsub
  refine ⟨A,fit,hA,hmeas,fun t m ht hm => ?_⟩
  obtain ⟨C,H,hC,hH,hf⟩ := hfit t m ht hm
  obtain ⟨b,hb,hu⟩ := uniform_raw_sampler (ι := ι) (ℓ := ℓ) hδ hR hH
  refine ⟨C,b,hC,hb,fun K d c D W B B₂ hK hd hc hD hW hB hB' => ?_⟩
  obtain ⟨J,hJ,hcut⟩ := cutoff_growth hB hB'
  filter_upwards [hf K d (1+c) hK hd (by positivity), hu W B J hW hJ,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*R^2/δ)),
    eventually_gt_atTop 0] with n hn hr hn' hn₀
  intro τ hτ η hη Q _ s e L ν lam hL hs hsd hν hνd hlam h
  apply hn τ hτ η hη Q s e L ν lam (D+1) 95 (by norm_num) hs hsd hν hνd hlam
  intro θ hθ hnear
  obtain ⟨hl,hs',hk,hmean,t₀,ht₀,he,hloss⟩ := h θ hθ hnear
  refine ⟨hl,hs',hk,?_⟩
  rw [← raw_failure_real hδ (hsub θ hθ) (hτ.trans ht.le) hn']
  exact hr θ τ (hsub θ hθ) (hτ.trans ht.le) Q L t₀ (hcut n L hn₀ hL) ht₀ hloss
    (s θ) (e θ) D c hD he hmean

end GraphClustering.Path.Basis
end
