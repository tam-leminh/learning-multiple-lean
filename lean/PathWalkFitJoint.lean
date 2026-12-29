module

public import PathWalkFit

/-! Degree fit and path estimates under one probability law. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open MeasureTheory Filter Real Degree LocalLaw PairTest Finset

variable {ℓ n : ℕ} {δ R : ℝ}

def walkJointSuccess (P : Population ℓ) (θ : Graph n → Param ℓ) (B₁ B₂ G d D c C : ℝ) :
    Set (Vertex n ℓ) :=
  walkSuccess P θ B₁ B₂ G d D c ∩ {v | paramDistance (θ v.1.2.1) P.η ≤ C * √(log n / n)}

private theorem graph_measurable (A : Set (Graph n)) :
    MeasurableSet {v : Vertex n ℓ | v.1.2.1 ∈ A} :=
  (Set.toFinite A).measurableSet.preimage
    (measurable_fst.comp (measurable_snd.comp measurable_fst))

theorem walkJointSuccess_measurable (P : Population ℓ) (θ : Graph n → Param ℓ)
    (B₁ B₂ G d D c C : ℝ) :
    MeasurableSet (walkJointSuccess P θ B₁ B₂ G d D c C) :=
  (walkSuccess_measurable P θ B₁ B₂ G d D c).inter
    (graph_measurable {g | paramDistance (θ g) P.η ≤ C * √(log n / n)})

variable [NeZero ℓ]

/-- Integrating the auxiliary draws and loadings leaves the original graph
law even though the posterior indices depend on the graph itself. -/
theorem walkLaw_graph {P : Population ℓ} {θ : Graph n → Param ℓ}
    (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hθ : ∀ g, InBox δ R (θ g)) (hn : 4 * R^2 / δ ≤ n) (A : Set (Graph n)) :
    (walkLaw P θ).real {v | v.1.2.1 ∈ A} =
      graphAvg P.η P.τ (Set.indicator A (fun _ => 1)) := by
  rw [walkLaw_real hδ hη hθ hn (graph_measurable A)]
  simp only [Expect, graphAvg, edgeAvg, fittedMass, weight, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun g _ => ?_
  by_cases hg : g ∈ A
  · simp only [Set.mem_ofPred_eq, hg, Set.ofPred_true, probReal_univ, mul_one,
      Set.indicator_of_mem hg, ← mul_sum,
      product_total (w := fun i => posterior (θ g) (Degree.degree g i))
        (fun i => posterior_sum hδ (hθ g) _)]
  · simp [hg]

/-- Lemma 18 with the accompanying accuracy of the same-graph fitted
parameter. Both estimates hold on a single measurable event. -/
theorem fitted_walk_joint {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧ FitGrid S A fit ∧
    ∀ B₀ B₁ B₂ ρ G d Λ m : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < m → WalkMoments ℓ δ R B₂ G ρ →
    ∃ C D c : ℝ, 0 < C ∧ 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, P.η ∈ S → |P.τ| ≤ 1 - ρ →
      P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun g : Graph n => fit n (histogram ℓ g)
      IsProbabilityMeasure (walkLaw P θ) ∧
      MeasurableSet (walkJointSuccess P θ B₁ B₂ G d D c C) ∧
      1 - (2*C + A * √95) * (n : ℝ)^(-m) ≤
        (walkLaw P θ).real (walkJointSuccess P θ B₁ B₂ G d D c C) := by
  obtain ⟨A,fit,hA,hgrid,hfit⟩ := fitted_walk_bounds hδ hR hbox hsub
  refine ⟨A,fit,hA,hgrid,?_⟩
  intro B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm hmom
  obtain ⟨C,D,c,hC,hD,hc,hmain⟩ :=
    hfit B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm hmom
  refine ⟨C,D,c,hC,hD,hc,?_⟩
  filter_upwards [hmain, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4*R^2/δ))]
    with n hn hn₀ hn'
  intro P hη hτ hp hΛ θ
  obtain ⟨hprob,hacc,hmeas,hpath⟩ := hn P hη hτ hp hΛ
  have hjoint := walkJointSuccess_measurable P θ B₁ B₂ G d D c C
  refine ⟨hprob,hjoint,?_⟩
  let H := {g : Graph n | C * √(log n / n) < paramDistance (θ g) P.η}
  have hfail : (walkLaw P θ).real {v | v.1.2.1 ∈ H} ≤ C * (n : ℝ)^(-m) := by
    have hf (g) : InBox δ R (θ g) := hsub _ (hgrid.mem hn₀ _)
    rw [walkLaw_graph hδ (hsub _ hη) hf hn' H]
    have hi : Set.indicator H (fun _ => (1:ℝ)) = fun g =>
        if C * √(log n / n) < paramDistance (θ g) P.η then 1 else 0 := by
      funext g
      by_cases h : C * √(log n / n) < paramDistance (θ g) P.η
      · exact (Set.indicator_of_mem (show g ∈ H from h) _).trans (ite_eq_left h).symm
      · exact (Set.indicator_of_notMem (show g ∉ H from h) _).trans (ite_eq_right h).symm
    rw [hi]
    exact hacc
  have hsub' : (walkJointSuccess P θ B₁ B₂ G d D c C)ᶜ ⊆
      (walkSuccess P θ B₁ B₂ G d D c)ᶜ ∪ {v | v.1.2.1 ∈ H} := by
    intro v hv
    refine or_iff_not_imp_left.mpr fun hs => ?_
    change C * √(log n / n) < paramDistance (θ v.1.2.1) P.η
    exact lt_of_not_ge fun h => hv ⟨not_not.mp hs, h⟩
  have hbad := (measureReal_mono (μ := walkLaw P θ) hsub').trans (measureReal_union_le _ _)
  rw [measureReal_compl hjoint, measureReal_compl hmeas, probReal_univ] at hbad
  linarith only [hbad,hfail,hpath]

end GraphClustering.Path.Basis
end
