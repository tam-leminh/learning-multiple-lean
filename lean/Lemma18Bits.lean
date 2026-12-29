module

public import PathRawEvent

/-! Step 7 of Lemma 18 from the raw graph, with finite words for both posterior sampling and coloring. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphSample GraphClustering.Cycle.Compute
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Path.Raw

variable {n ℓ j : ℕ} [NeZero ℓ]
variable {δ R B₀ B₁ B₂ ρ G d M : ℝ}

/-- Raw graph version at a known degree law. For each population the
program may use its supplied degree parameter as a fixed literal. -/
theorem lemma18_bits_true (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ) :
    ∃ (j k a b : ℕ) (D c : ℝ), 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, Program ℓ n j k (Basis.walkCutoff n B₂) a b ∧
    ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      Success j k P (fun _ => P.η) n B₁ B₂ G d D c M (97 + ℓ) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (M+1)
  obtain ⟨k,p,D,c,hD,hc,hw⟩ :=
    Approx.lemma18_algorithm_true (ℓ := ℓ) hδ hR h₀ h₁ h₂ hB hρ hG hd hM Λ
  obtain ⟨a,b,hcost⟩ := full_cost ℓ j p
  refine ⟨j,k,a,b,D,c,hD,hc,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*R^2/δ))] with n hn hn' hsize
  refine ⟨hcost hn' hn.1,?_⟩
  intro P hη hτ hb hΛ
  exact success_of_guarantee (P := P) (f := fun _ => P.η) hδ hη (fun _ => hη)
    hsize hn' hj.le (hn.2 P hη hτ hb hΛ)

/-- A single function of the graph, posterior bits and color bits
works simultaneously for all populations and all eligible candidates.
Only the interaction is needed to evaluate a particular path matrix. -/
theorem lemma18_bits_fitted (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    ∃ (j k a b : ℕ) (D c F : ℝ), 0 < D ∧ 0 < c ∧ 0 < F ∧
    ∀ᶠ n : ℕ in atTop, Program ℓ n j k (Basis.walkCutoff n B₂) a b ∧
    ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      Success j k P (NetFit.fit δ R n) n B₁ B₂ G d D c M F := by
  obtain ⟨j,hj⟩ := exists_nat_gt (M+1)
  obtain ⟨k,p,D,c,F,hD,hc,hF,hw⟩ :=
    Approx.lemma18_algorithm_fitted hδ hR h₀ h₁ h₂ hB hρ hG hd hM Λ hbox
  obtain ⟨a,b,hcost⟩ := full_cost ℓ j p
  have hgrid := NetFit.fit_grid hδ hR hbox
  refine ⟨j,k,a,b,D,c,F+ℓ,hD,hc,by positivity,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*(R+1)^2/(δ/2)))] with n hn hn' hsize
  refine ⟨hcost hn' hn.1,?_⟩
  intro P hη hτ hb hΛ
  exact success_of_guarantee (P := P) (f := NetFit.fit δ R n) (half_pos hδ)
    (NetFit.enlarge hδ hη) (fun g => hgrid.mem hn' (histogram ℓ g))
    hsize hn' hj.le (hn.2 P hη hτ hb hΛ)

/-- The same guarantee for fitting within an arbitrary fixed nonempty
subset of the parameter box. The fit is chosen before the exponents. -/
theorem lemma18_bits_grid {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → Histogram ℓ → Param ℓ), 0 < A ∧ Basis.FitGrid S A fit ∧
    ∀ B₀ B₁ B₂ ρ G d Λ M : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < M →
    ∃ (j k a b : ℕ) (D c F : ℝ), 0 < D ∧ 0 < c ∧ 0 < F ∧
    ∀ᶠ n : ℕ in atTop, Program ℓ n j k (Basis.walkCutoff n B₂) a b ∧
    ∀ P : Population ℓ, P.η ∈ S → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      Success j k P (fit n) n B₁ B₂ G d D c M F := by
  obtain ⟨A,fit,hA,hgrid,hu⟩ := Approx.lemma18_algorithm_grid hδ hR hbox hsub
  refine ⟨A,fit,hA,hgrid,?_⟩
  intro B₀ B₁ B₂ ρ G d Λ M h₀ h₁ h₂ hB hρ hG hd hM
  obtain ⟨j,hj⟩ := exists_nat_gt (M+1)
  obtain ⟨k,p,D,c,F,hD,hc,hF,hw⟩ := hu B₀ B₁ B₂ ρ G d Λ M h₀ h₁ h₂ hB hρ hG hd hM
  obtain ⟨a,b,hcost⟩ := full_cost ℓ j p
  refine ⟨j,k,a,b,D,c,F+ℓ,hD,hc,by positivity,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*R^2/δ))] with n hn hn' hsize
  refine ⟨hcost hn' hn.1,?_⟩
  intro P hη hτ hb hΛ
  exact success_of_guarantee (P := P) (f := fit n) hδ (hsub _ hη)
    (fun g => hsub _ (hgrid.mem hn' (histogram ℓ g))) hsize hn' hj.le (hn.2 P hη hτ hb hΛ)

end GraphClustering.Path.Raw
end
