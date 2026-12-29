module

public import GraphRefresh
public import ReplicateGraphForms

/-! Independent posterior draws from the known law preserve the joint law of the hidden variables and graph. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {P : Population ℓ}
variable {x : Draw n ℓ} {z : Loads n} {w : E p} {g : Graph n} {u : Fin n → Fin ℓ}
variable {δ R b α C A B B₁ B₂ η D c s ν Λ d ε : ℝ}
variable [NeZero ℓ]


abbrev Table (n ℓ : ℕ) := Graph n → Fin n → Fin ℓ

def tableWeight (P : Population ℓ) (g : Graph n) (u : Fin n → Fin ℓ) :=
  ∏ i, posterior P.η (degree g i) (u i)

def tableLaw (P : Population ℓ) (n : ℕ) : Measure (Table n ℓ) :=
  Measure.pi fun g => Path.Basis.atomLaw (tableWeight P g)

instance posterior_prob (P : Population ℓ) (g : Graph n) :
    IsProbabilityMeasure (Path.Basis.atomLaw (tableWeight P g)) := by
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  exact Path.Basis.atomLaw_prob
    (fun u => prod_nonneg fun i _ => (posterior_pos hδ hη _ _).le)
    (product_total (w := fun i => posterior P.η (degree g i)) (fun i => posterior_sum hδ hη _))

instance tableLaw_prob (P : Population ℓ) (n : ℕ) : IsProbabilityMeasure (tableLaw P n) := by
  unfold tableLaw
  infer_instance

theorem table_integral (P : Population ℓ) (g : Graph n) (f : (Fin n → Fin ℓ) → ℝ≥0∞) :
    (∫⁻ t, f (t g) ∂tableLaw P n) = ∑ u, ENNReal.ofReal (tableWeight P g u) * f u := by
  have he := (measurePreserving_eval (fun a : Graph n =>
    Path.Basis.atomLaw (tableWeight P a)) g).lintegral_comp (measurable_of_countable f)
  refine he.trans ?_
  simp only [Path.Basis.atomLaw,lintegral_finsetSum_measure,lintegral_smul_measure,
    lintegral_dirac,smul_eq_mul]

def replaceAux (v : Vertex n ℓ × Table n ℓ) : Vertex n ℓ :=
  ((v.1.1.1, v.1.1.2.1, v.2 v.1.1.2.1),v.1.2)

omit [NeZero ℓ] in
theorem replace_meas : Measurable (replaceAux (n := n) (ℓ := ℓ)) := by
  have ha : Measurable (fun v : Vertex n ℓ × Table n ℓ => v.2 v.1.1.2.1) :=
    (measurable_of_countable (fun z : Graph n × Table n ℓ => z.2 z.1)).comp
    (measurable_fst.fst.snd.fst.prodMk measurable_snd)
  exact (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.fst.prodMk ha)).prodMk
    measurable_fst.snd

theorem replace_section (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 2*R^2/δ ≤ n) {S : Set (Vertex n ℓ)} (hS : MeasurableSet S) (t : Table n ℓ) :
    Empirical.law P n {v | replaceAux (v,t) ∈ S} =
      ∑ x, ∑ g, ENNReal.ofReal (Path.weight P.η P.τ (x,g)) *
        GraphSample.sectionProb P S x g (t g) := by
  rw [vertexLaw_apply (A := {v | replaceAux (v,t) ∈ S})
    (replace_meas.comp (measurable_id.prodMk (measurable_const (a := t))) hS)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun g _ => ?_
  change (∑ u, ENNReal.ofReal (Path.jointMass P.η P.τ x g u) *
    GraphSample.sectionProb P S x g (t g)) = _
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    Path.jointMass_nonneg hδ hη P.interaction.le hn _ _ i),Path.jointMass_marginal hδ hη]
  rfl

theorem replace_preserving (P : Population ℓ) :
    ∀ᶠ n in atTop, MeasurePreserving replaceAux
      ((Empirical.law P n).prod (tableLaw P n)) (Empirical.law P n) := by
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 * R^2 / δ))] with n hn'
  have hn : 2*R^2/δ ≤ n := le_trans (div_le_div_of_nonneg_right
    (by nlinarith [sq_nonneg R] : 2*R^2 ≤ 4*R^2) hδ.le) hn'
  have := vertexLaw_prob hδ hη P.interaction.le hn (ν := P.b)
  refine ⟨replace_meas,?_⟩
  ext S hS
  rw [Measure.map_apply replace_meas hS,Measure.prod_apply_symm (replace_meas hS)]
  let f (x : Draw n ℓ) (g : Graph n) (t : Table n ℓ) :=
    ENNReal.ofReal (Path.weight P.η P.τ (x,g)) * GraphSample.sectionProb P S x g (t g)
  have ms (x : Draw n ℓ) (g : Graph n) :
      Measurable fun t : Table n ℓ => GraphSample.sectionProb P S x g (t g) :=
    measurable_of_countable _
  have hm (x g) : Measurable (f x g) := measurable_const.mul (ms x g)
  change (∫⁻ t, Empirical.law P n {v | replaceAux (v,t) ∈ S} ∂tableLaw P n) = _
  simp_rw [replace_section hδ hη hn hS]
  change (∫⁻ t, ∑ x, ∑ g, f x g t ∂tableLaw P n) = vertexLaw _ _ _ _ S
  rw [vertexLaw_apply hS,lintegral_finsetSum _ (fun x _ => Finset.measurable_fun_sum _ (fun g _ => hm x g))]
  refine sum_congr rfl fun x _ => ?_
  rw [lintegral_finsetSum _ (fun g _ => hm x g)]
  refine sum_congr rfl fun g _ => ?_
  unfold f
  rw [lintegral_const_mul _ (ms x g),table_integral P g (GraphSample.sectionProb P S x g),mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (Path.weight_nonneg hδ hη P.interaction.le hn' _)]
  rfl

end GraphClustering.Recovery
end
