module

public import PathRawBits

/-! The original graph and latent variables are kept fixed. A fresh independent
uniform for each vertex restores the auxiliary index at its observed degree. -/

@[expose] public section
noncomputable section
open MeasureTheory Finset GraphClustering.Degree GraphClustering.LocalLaw
open GraphClustering.PairTest GraphClustering.GraphSample
open scoped ENNReal Classical
namespace GraphClustering.Path.Raw

variable {n ℓ : ℕ} {P : Population ℓ} {δ R : ℝ} {θ : Graph n → Param ℓ} {η : Param ℓ}

private theorem forget_measurable : Measurable (forgetVertex (n := n) (ℓ := ℓ)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)

private theorem edge_size (hδ : 0 < δ) (hn : 4*R^2/δ ≤ n) : 2*R^2/δ ≤ n :=
  le_trans (div_le_div_of_nonneg_right
    (by nlinarith [sq_nonneg R] : 2*R^2 ≤ 4*R^2) hδ.le) hn

variable [NeZero ℓ]

theorem raw_prob (hδ : 0 < δ) (hη : InBox δ R P.η) (hn : 4*R^2/δ ≤ n) :
    IsProbabilityMeasure (rawLaw P n) := by
  let _ := vertexLaw_prob hδ hη P.interaction.le (edge_size hδ hn) (ν := P.b)
  exact (Measure.isProbabilityMeasure_map_iff forget_measurable.aemeasurable).mpr inferInstance

private theorem indices_measurable (hδ : 0 < δ) (hη : InBox δ R η) (g : Graph n) :
    Measurable (indices η g) :=
  Measurable.of_eval fun i => (measurable_sample
    (fun j => (posterior_pos hδ hη (Degree.degree g i) j).le) (posterior_sum hδ hη _)).comp
      (measurable_pi_apply i)

private theorem augment_measurable (hδ : 0 < δ) (hθ : ∀ g, InBox δ R (θ g)) :
    Measurable (augment θ) := by
  have hm : Measurable (fun x : Graph n × Seed n => indices (θ x.1) x.1 x.2) :=
    measurable_from_prod_countable_right (fun g => indices_measurable hδ (hθ g) g)
  exact (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    (hm.comp (measurable_fst.snd.fst.prodMk measurable_snd)))).prodMk measurable_fst.snd.snd

private def mass (η : Param ℓ) (g : Graph n) (a : Fin n → Fin ℓ) :=
  ∏ i, posterior η (Degree.degree g i) (a i)

private theorem indices_preserving (hδ : 0 < δ) (hη : InBox δ R η) (g : Graph n) :
    MeasurePreserving (indices η g) (coins n) (Basis.atomLaw (mass η g)) := by
  have hp (i : Fin n) (j : Fin ℓ) : 0 ≤ posterior η (Degree.degree g i) j :=
    (posterior_pos hδ hη _ j).le
  have hm := indices_measurable hδ hη g
  refine ⟨hm,Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _),
    Basis.atomLaw_single (show ∀ b, 0 ≤ mass η g b from
      fun b => prod_nonneg (fun i _ => hp i (b i)))]
  have hs : indices η g ⁻¹' {a} =
      Set.univ.pi (fun i => sample (posterior η (Degree.degree g i)) ⁻¹' {a i}) := by
    ext r
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies]
    exact funext_iff
  rw [hs,coins,Measure.pi_pi,mass,ENNReal.ofReal_prod_of_nonneg (fun i _ => hp i _)]
  exact prod_congr rfl fun i _ => sample_mass (hp i) (posterior_sum hδ hη _) _

private theorem integrate_indices (hδ : 0 < δ) (hη : InBox δ R η) (g : Graph n)
    (f : (Fin n → Fin ℓ) → ℝ≥0∞) :
    (∫⁻ u, f (indices η g u) ∂coins n) = ∑ a, ENNReal.ofReal (mass η g a) * f a := by
  rw [(indices_preserving hδ hη g).lintegral_comp (measurable_of_countable f)]
  simp only [Basis.atomLaw,lintegral_finsetSum_measure,lintegral_smul_measure,
    lintegral_dirac,smul_eq_mul]

private theorem raw_section (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hθ : ∀ g, InBox δ R (θ g)) (hn : 4*R^2/δ ≤ n)
    {E : Set (Vertex n ℓ)} (hE : MeasurableSet E) (r : Seed n) :
    rawLaw P n {v | augment θ (v,r) ∈ E} =
      ∑ z, ∑ g, ENNReal.ofReal (weight P.η P.τ (z,g)) *
        sectionProb P E z g (indices (θ g) g r) := by
  have hm : MeasurableSet {v | augment θ (v,r) ∈ E} :=
    ((augment_measurable hδ hθ).comp (measurable_id.prodMk (measurable_const (a := r)))) hE
  rw [rawLaw,Measure.map_apply forget_measurable hm,vertexLaw_apply (hm.preimage forget_measurable)]
  refine sum_congr rfl fun z _ => sum_congr rfl fun g _ => ?_
  change (∑ a, ENNReal.ofReal (jointMass P.η P.τ z g a) *
    sectionProb P E z g (indices (θ g) g r)) = _
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    jointMass_nonneg hδ hη P.interaction.le (edge_size hδ hn) _ _ i),jointMass_marginal hδ hη]
  rfl

/-- Any graph-dependent parameter in the box can be used for the posterior.
Its draws have exactly the joint law used by the walk estimates. -/
theorem augment_preserving (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hθ : ∀ g, InBox δ R (θ g)) (hn : 4*R^2/δ ≤ n) :
    MeasurePreserving (augment θ) ((rawLaw P n).prod (coins n)) (Basis.walkLaw P θ) := by
  let _ := raw_prob hδ hη hn
  have hm := augment_measurable hδ hθ
  refine ⟨hm,?_⟩
  ext E hE
  rw [Measure.map_apply hm hE,Measure.prod_apply_symm (hm hE)]
  let f (z : Fin n → Label ℓ) (g : Graph n) (r : Seed n) :=
    ENNReal.ofReal (weight P.η P.τ (z,g)) * sectionProb P E z g (indices (θ g) g r)
  have ms (z g) : Measurable fun r => sectionProb P E z g (indices (θ g) g r) :=
    (measurable_of_countable (sectionProb P E z g)).comp (indices_measurable hδ (hθ g) g)
  have mf (z g) : Measurable (f z g) := measurable_const.mul (ms z g)
  change (∫⁻ r, rawLaw P n {v | augment θ (v,r) ∈ E} ∂coins n) = _
  simp_rw [raw_section hδ hη hθ hn hE]
  change (∫⁻ r, ∑ z, ∑ g, f z g r ∂coins n) = _
  simp only [Basis.walkLaw,experiment,sum_apply,smul_apply,smul_eq_mul]
  rw [lintegral_finsetSum _ (fun z _ => Finset.measurable_fun_sum _ (fun g _ => mf z g))]
  refine sum_congr rfl fun z _ => ?_
  rw [lintegral_finsetSum _ (fun g _ => mf z g)]
  refine sum_congr rfl fun g _ => ?_
  unfold f
  rw [lintegral_const_mul _ (ms z g),
    integrate_indices hδ (hθ g) g (sectionProb P E z g), Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change _ = ENNReal.ofReal (weight P.η P.τ (z,g) * mass (θ g) g a) *
    ((loadingLaw P.b z).map (fun b => ((z,g,a),b))) E
  rw [ENNReal.ofReal_mul (weight_nonneg hδ hη P.interaction.le hn _),
    Measure.map_apply (by fun_prop) hE,mul_assoc]
  rfl

end GraphClustering.Path.Raw
end
