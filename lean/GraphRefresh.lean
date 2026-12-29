module

public import GraphRandom

/-! A fitted posterior draw replaces the auxiliary types without changing the latent variables or loadings. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}


def refresh (F : Classes ℓ) (z : Vertex n ℓ × Seed n) : Vertex n ℓ :=
  ((z.1.1.1, z.1.1.2.1, draw F z.1.1.2.1 z.2), z.1.2)

theorem measurable_refresh (F : Classes ℓ) : Measurable (refresh (n := n) F) :=
  (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.fst.prodMk
    ((draw_joint F).comp (measurable_fst.fst.snd.fst.prodMk measurable_snd)))).prodMk
      measurable_fst.snd

theorem integrate_draw (F : Classes ℓ) (x : Graph n) (f : (Fin n → Fin ℓ) → ℝ≥0∞) :
    (∫⁻ r, f (draw F x r) ∂coins n) = ∑ a, ENNReal.ofReal (probabilities F x a) * f a := by
  rw [(sample_draw F x).lintegral_comp (measurable_of_countable f)]
  simp only [Path.Basis.atomLaw,lintegral_finsetSum_measure,lintegral_smul_measure,
    lintegral_dirac,smul_eq_mul]

def sectionProb (P : Population ℓ) (E : Set (Vertex n ℓ)) (z : Fin n → Label ℓ)
    (x : Graph n) (a : Fin n → Fin ℓ) :=
  loadingLaw P.b z {b | ((z,x,a),b) ∈ E}

theorem refreshed_section (F : Classes ℓ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 2*R^2/δ ≤ n) {E : Set (Vertex n ℓ)} (hE : MeasurableSet E)
    (r : Seed n) :
    vertexLaw n P.η P.τ P.b {v | refresh F (v,r) ∈ E} =
      ∑ z, ∑ x, ENNReal.ofReal (Path.weight P.η P.τ (z,x)) *
        sectionProb P E z x (draw F x r) := by
  rw [vertexLaw_apply (A := {v | refresh F (v,r) ∈ E}) ((measurable_refresh F).comp (measurable_id.prodMk
    (measurable_const (a := r))) hE)]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
  change (∑ a, ENNReal.ofReal (Path.jointMass P.η P.τ z x a) *
    sectionProb P E z x (draw F x r)) = _
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    Path.jointMass_nonneg hδ hη P.interaction.le hn _ _ i),Path.jointMass_marginal hδ hη]
  rfl

theorem refresh_preserving (F : Classes ℓ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 4*R^2/δ ≤ n) :
    MeasurePreserving (refresh F) ((vertexLaw n P.η P.τ P.b).prod (coins n))
      (Path.Basis.walkLaw P (CandidateNet.fit F)) := by
  have hn' : 2*R^2/δ ≤ n := le_trans (div_le_div_of_nonneg_right
    (by nlinarith [sq_nonneg R] : 2*R^2 ≤ 4*R^2) hδ.le) hn
  have := vertexLaw_prob hδ hη P.interaction.le hn' (ν := P.b)
  refine ⟨measurable_refresh F,?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_refresh F) hE,Measure.prod_apply_symm (measurable_refresh F hE)]
  let f (z : Fin n → Label ℓ) (x : Graph n) (r : Seed n) :=
    ENNReal.ofReal (Path.weight P.η P.τ (z,x)) * sectionProb P E z x (draw F x r)
  have ms (z x) : Measurable fun r => sectionProb P E z x (draw F x r) :=
    (measurable_of_countable (sectionProb P E z x)).comp (draw_measurable F x)
  have hm (z x) : Measurable (f z x) := measurable_const.mul (ms z x)
  change (∫⁻ r, vertexLaw n P.η P.τ P.b {v | refresh F (v,r) ∈ E} ∂coins n) = _
  simp_rw [refreshed_section F hδ hη hn' hE]
  change (∫⁻ r, ∑ z, ∑ x, f z x r ∂coins n) = _
  simp only [Path.Basis.walkLaw,Path.experiment,sum_apply,smul_apply,smul_eq_mul]
  rw [lintegral_finsetSum _ (fun z _ => Finset.measurable_fun_sum _ (fun x _ => hm z x))]
  refine sum_congr rfl fun z _ => ?_
  rw [lintegral_finsetSum _ (fun x _ => hm z x)]
  refine sum_congr rfl fun x _ => ?_
  unfold f
  rw [lintegral_const_mul _ (ms z x),
    integrate_draw F x (sectionProb P E z x),Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change _ = ENNReal.ofReal (Path.weight P.η P.τ (z,x) * probabilities F x a) *
    ((loadingLaw P.b z).map (fun b => ((z,x,a),b))) E
  rw [ENNReal.ofReal_mul (Path.weight_nonneg hδ hη P.interaction.le hn _),
    Measure.map_apply (by fun_prop) hE,mul_assoc]
  rfl

end GraphClustering.GraphSample
end
