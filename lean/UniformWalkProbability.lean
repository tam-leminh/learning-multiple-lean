module

public import PathRawEvent
public import UniformFitJoint

/-! The dyadic fit supplies the hypotheses of the high probability estimate
for the standalone, finite bit version of the path algorithm. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real Matrix
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.Path GraphClustering.Path.Basis GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Path.Approx

variable {ℓ : ℕ} [NeZero ℓ] {δ R B₀ B₁ B₂ ρ G d M : ℝ}

/-- Transfer the joint guarantee for the dyadic fit to color coding. -/
theorem dyadic_guarantee (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    ∃ (k p : ℕ) (D c F : ℝ), 0 < D ∧ 0 < c ∧ 0 < F ∧
    ∀ᶠ n : ℕ in atTop, Color.BitProgram n (walkCutoff n B₂) k p ∧
    ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun g : Graph n => UniformFit.fit δ R n (histogram ℓ g)
      Guarantee k P θ B₁ B₂ G d D c M F := by
  obtain ⟨A,hA,hgrid,hfit⟩ := UniformFit.fit_joint hδ hR hbox
  obtain ⟨C,D,c,hC,hD,hc,hw⟩ := hfit B₀ B₁ B₂ ρ G d Λ M h₀ h₁ h₂ hB hρ hG hd hM
  have hδ' : 0 < δ/2 := by positivity
  have hR' : δ/2 ≤ R+1 := by linarith
  obtain ⟨k,p,hbit⟩ := transfer (ℓ := ℓ) hδ' hR' h₀ h₁ h₂ hB hG hd Λ M C D c (2*C + A*√95)
  refine ⟨k,p,D,c,2*C + A*√95 + 2,hD,hc,by positivity,?_⟩
  filter_upwards [hw,hbit,eventually_gt_atTop 0] with n h hb hn
  refine ⟨hb.1,?_⟩
  intro P hP hτ hB' hΛ θ
  obtain ⟨hp,hm,hprob⟩ := h P hP hτ hB' hΛ
  exact hb.2 P θ _ (NetFit.enlarge hδ hP) hB' hΛ (fun g => hgrid.mem hn (histogram ℓ g))
    hp hm hprob Set.Subset.rfl

end GraphClustering.Path.Approx

namespace GraphClustering.Path.Raw
open GraphClustering.GraphSample GraphClustering.Cycle.Compute

variable {ℓ : ℕ} [NeZero ℓ] {δ R B₀ B₁ B₂ ρ G d M : ℝ}

/-- The posterior uses the precision index n^j, tuned to the requested
tail exponent M independently of the accuracy of the coloring step. -/
theorem dyadic_bits (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    ∃ (j k p : ℕ) (D c F : ℝ), 0 < D ∧ 0 < c ∧ 0 < F ∧
    ∀ᶠ n : ℕ in atTop, Color.BitProgram n (Basis.walkCutoff n B₂) k p ∧
    ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      Success j k P (UniformFit.fit δ R n) n B₁ B₂ G d D c M F := by
  obtain ⟨j,hj⟩ := exists_nat_gt (M+1)
  obtain ⟨k,p,D,c,F,hD,hc,hF,hw⟩ :=
    Approx.dyadic_guarantee hδ hR h₀ h₁ h₂ hB hρ hG hd hM Λ hbox
  have hgrid := UniformFit.fit_grid hδ hR hbox
  refine ⟨j,k,p,D,c,F+ℓ,hD,hc,by positivity,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*(R+1)^2/(δ/2)))] with n hn hn' hsize
  refine ⟨hn.1,?_⟩
  intro P hη hτ hb hΛ
  exact success_of_guarantee (P := P) (f := UniformFit.fit δ R n) (half_pos hδ)
    (NetFit.enlarge hδ hη) (fun g => hgrid.mem hn' (histogram ℓ g))
    hsize hn' hj.le (hn.2 P hη hτ hb hΛ)

end GraphClustering.Path.Raw
end
