module

public import LikelihoodProduct

/-! Recovering the original joint law of the graph and marks from the reference weights. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}
variable {d : Fin n → ℕ}
variable {f k : Extra n p ℓ}


theorem graph_weight [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    (g : Graph n) (a : Aux n ℓ) (x : Draw n ℓ) :
    ENNReal.ofReal (Path.jointMass P.η P.τ x g a) =
      ENNReal.ofReal (graphProb P.η g) * ENNReal.ofReal (auxiliary P.η g a) *
        ENNReal.ofReal (Pressure.postWeight P.η (degree g) x) * graphMult P g x := by
  obtain ⟨d₀,hd,hP⟩ := h.box
  have ha : 0 ≤ auxiliary P.η g a := prod_nonneg fun _ _ => (posterior_pos hd hP _ _).le
  have hg := graphProb_nonneg P.η g
  have hp := Pressure.post_nonneg hd hP (degree g) x
  rw [graph_factor hd hP,ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hg ha) hp),
    ENNReal.ofReal_mul (mul_nonneg hg ha),ENNReal.ofReal_mul hg,
    ENNReal.ofReal_mul (ratio_nonneg (s.regime h) h.pos h.mean_lower x g)]
  rfl

theorem vertex_int [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    {u : Vertex n ℓ → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ v, u v ∂Empirical.law P n) = shared P fun g a =>
      ∫⁻ m, graphMult P g m.1 * u ((m.1,g,a),m.2) ∂postLaw P (degree g) := by
  have hm (g : Graph n) (a : Aux n ℓ) :
      Measurable (fun m : Mark n ℓ => graphMult P g m.1 * u ((m.1,g,a),m.2)) := by
    exact measurable_from_prod_countable_right fun x =>
      (measurable_const (a := graphMult P g x)).mul
        (hu.comp ((measurable_const (a := (x,g,a))).prodMk measurable_id))
  simp only [Empirical.law,vertexLaw,lintegral_finsetSum_measure,lintegral_smul_measure,
    smul_eq_mul,shared,graphMean,post_int P _ (hm _ _),Pressure.postMean,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  rw [graph_weight s h,lintegral_map hu (show Measurable
    (fun z : Loads n => ((x,g,a),z)) from measurable_const.prodMk measurable_id),
    lintegral_const_mul' _ _ (mult_finite P g x)]
  simp only [mul_assoc]

theorem mjoint_term (P : Population ℓ) (g : Graph n) (a : Aux n ℓ)
    {u : E p × Vertex n ℓ → ℝ≥0∞} (hu : Measurable u) :
    Measurable (fun r : E p × Mark n ℓ =>
      graphMult P g r.2.1 * u (r.1,(r.2.1,g,a),r.2.2)) := by
  have hm : Measurable (graphMult P g) := measurable_of_countable _
  exact (hm.comp measurable_snd.fst).mul (hu.comp (measurable_fst.prodMk
    ((measurable_snd.fst.prodMk measurable_const).prodMk measurable_snd.snd)))

theorem draw_int [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    {u : E p × Vertex n ℓ → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ v, u v ∂drawLaw P n p) = shared P fun g a =>
      ∫⁻ w, ∫⁻ m, graphMult P g m.1 * u (w,(m.1,g,a),m.2)
        ∂postLaw P (degree g) ∂stdGaussian (E p) := by
  let := (s.regime h).prob
  rw [drawLaw,lintegral_prod _ hu.aemeasurable]
  refine Eq.trans (lintegral_congr (fun w => vertex_int s h
    (u := fun v => u (w,v)) (hu.comp (measurable_const.prodMk measurable_id)))) ?_
  exact shared_swap _ P (fun g a => (mjoint_term P g a hu).lintegral_prod_right')

end GraphClustering.Likelihood
end
