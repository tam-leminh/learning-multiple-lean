module

public import GraphApproxInput
public import GraphRetain

/-! The original high-probability graph event also supplies uniform normalization bounds. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphApprox

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphInputs ProbabilityTheory GraphRetain

variable {ℓ n p : ℕ} {F : Classes ℓ} {B₁ B₂ A b : ℝ}
variable {P : Population ℓ} {levels : ℕ → ℝ}

theorem retain_explicit [NeZero ℓ] (m : ℕ) [NeZero m] (S : Setup F B₁)
    (hB : B₁ < B₂) (hB' : B₂ < 1) (hb : 1 ≤ b) (hA : 0 < A)
    (hw : Window levels A) (g : Given) :
    ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ ∃ W : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Probe.Side n p b → ∀ P ∈ F.atLevel (levels n),
      let law := Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)
      IsProbabilityMeasure law ∧
      ∃ E : Set (Fin m → Probe.E p × PairTest.Vertex n ℓ), MeasurableSet E ∧
        iid m ((stdGaussian (Probe.E p)).prod law) Eᶜ ≤ cost m b W n ∧
        ∀ x ∈ E, let ξ := CandidateNet.fit F (x 0).2.1.2.1
                 Quality S n P ξ g C (levels n) ∧
                 ∀ i, Prepared F B₁ B₂ P ξ (x i).2 (fun j => (x i).1 j) (levels n) K := by
  obtain ⟨T,D,c,W,_,_,_,_,hlaw⟩ := good_law S hB hB' zero_lt_one
  let C := max T 1
  have hC : 1 ≤ C := le_max_right _ _
  obtain ⟨K,hK,hcontrol⟩ := control_eventually S hB hB' T C D c A b hA.le
  refine ⟨C,K,hC,hK,W,?_⟩
  have ht := Path.scale_tendsto_zero.const_mul c
  rw [mul_zero] at ht
  have hp := floorNorm_pos F
  filter_upwards [linked_eventually S hB hB' T C,
    ht.eventually (ge_mem_nhds (by positivity : (0:ℝ) < (floorNorm F)^2)),
    hlaw,hcontrol,S.ready hw hA hC,hw.2,
    hw.1.eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    (clock_inf hw.1).eventually (eventually_ge_atTop 1)] with n hlink hsmall hl hc hr ha hu ht
  intro p hs P hP law
  obtain ⟨hprob,hmeas,hgood⟩ := hl P _ hP hu
  rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hgood
  let U := radius p n b ×ˢ (Good F B₁ B₂ D c T P ∩ bounded n ℓ)
  have hm : MeasurableSet U := (radius_measurable p n b).prod (hmeas.inter (bounded_measurable n ℓ))
  refine ⟨hprob,{x | ∀ i, x i ∈ U},?_,?_,?_⟩
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => hm.preimage (measurable_pi_apply i)
  · exact iid_retain m hm (prod_retain (radius_bound hb hs) (walk_retain hmeas hgood))
  intro x hx ξ
  have hξ := fit_box F hs.hn (x 0).2.1.2.1
  have hd : dist ξ P.η ≤ C * CandidateNet.noise n :=
    (paramDistance_bounds ξ P.η).1.trans ((hx 0).2.1.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)))
  refine ⟨S.quality hr hC (last_search hs.hn ht) hP hξ hd g,?_⟩
  rw [← rho_eq hs.hn] at ha
  intro i
  refine prepared_of_linked (hlink P _ hP ξ hξ hd _ D c (hx i).2.1) (hx i).2.1 hsmall ?_
  exact hc p hs P _ hP hu ha ξ hξ hd _ _ (hx i).2.1 (hx i).2.2 (radius_norm hb hs (hx i).1)

theorem retain [NeZero ℓ] (m : ℕ) [NeZero m] (S : Setup F B₁)
    (hB : B₁ < B₂) (hB' : B₂ < 1) (hb : 1 ≤ b) (hA : 0 < A)
    (hw : Window levels A) (g : Given) :
    ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ ∃ cost : ℕ → ℝ≥0∞, Tendsto cost atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Probe.Side n p b → ∀ P ∈ F.atLevel (levels n),
      let law := Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)
      IsProbabilityMeasure law ∧
      ∃ E : Set (Fin m → Probe.E p × PairTest.Vertex n ℓ), MeasurableSet E ∧
        iid m ((stdGaussian (Probe.E p)).prod law) Eᶜ ≤ cost n ∧
        ∀ x ∈ E, let ξ := CandidateNet.fit F (x 0).2.1.2.1
                 Quality S n P ξ g C (levels n) ∧
                 ∀ i, Prepared F B₁ B₂ P ξ (x i).2 (fun j => (x i).1 j) (levels n) K := by
  obtain ⟨C,K,hC,hK,W,he⟩ := retain_explicit m S hB hB' hb hA hw g
  exact ⟨C,K,hC,hK,cost m b W,cost_zero m hb W,he⟩

end GraphClustering.GraphApprox
end
