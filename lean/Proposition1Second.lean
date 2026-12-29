module

public import PropOneRaw

/-! Recovery from one observed network when the fixed law is above the boundary. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood GraphClustering.Replicate GraphClustering.Reference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {P : Population ℓ}
variable {x : Draw n ℓ} {z : Loads n} {w : E p} {g : Graph n} {u : Fin n → Fin ℓ}
variable {δ R b α C A B B₁ B₂ η D c s ν Λ d ε : ℝ}


theorem success_distance {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X → S} (hg : Measurable g) (u : S → ℝ) (a : ℝ) :
    dist (μ.real {w | a ≤ u (g w)}) 1 = μ.real {w | u (g w) < a} := by
  have hh : MeasurableSet {w | u (g w) < a} :=
    (Set.to_countable {z | u z < a}).measurableSet.preimage hg
  have he := measureReal_compl (μ := μ) hh
  rw [probReal_univ,Set.compl_ofPred] at he
  simp only [not_lt] at he
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr measureReal_le_one),he]
  ring

/-- Proposition 1(ii). The measurable rule and the positive overlap
threshold are fixed before the sequence of dimensions is chosen. -/
theorem proposition1_ii (P : Population ℓ) (hb : 1 ≤ b) (hB : P.B < 1) (hl : 1 < P.ν^2*P.Phi) :
    ∃ (a : ℝ) (f : ∀ n p : ℕ, LoadingPath.Obs n p → Spins n),
      0 < a ∧ (∀ n p, Measurable (f n p)) ∧
      ∀ p : ℕ → ℕ, (∀ᶠ n in atTop, Side n (p n) b) →
        Tendsto (fun n => ((drawLaw P n (p n)).prod (stdGaussian (Angular.Data n (p n)))).real
          {w | a ≤ overlap (marks w.1.2.1.1) (f n (p n) (LoadingPath.oneRead P w))})
          atTop (𝓝 1) := by
  have : NeZero ℓ := by
    constructor
    intro he
    subst ℓ
    simpa using P.total
  obtain ⟨a,f,ha,hm,h⟩ := recovery_rules P hb hB hl
  refine ⟨a,f,ha,hm,?_⟩
  intro p hp
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp,h _ (half_pos hε),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*R^2/δ))] with n hpn hn hs
  have he : IsProbabilityMeasure (Empirical.law P n) :=
    vertexLaw_prob hδ hη P.interaction.le hs (ν := P.b)
  have hd : IsProbabilityMeasure (drawLaw P n (p n)) := by unfold drawLaw; infer_instance
  have hx : Measurable (fun w : (E (p n) × Vertex n ℓ) × Angular.Data n (p n) =>
      marks w.1.2.1.1) :=
    (measurable_of_countable marks).comp measurable_fst.snd.fst.fst
  exact (success_distance ((drawLaw P n (p n)).prod (stdGaussian (Angular.Data n (p n))))
    (hx.prodMk ((hm n (p n)).comp (LoadingPath.measurable_oneRead P)))
    (fun z => overlap z.1 z.2) a).trans_lt
      ((hn _ hpn).trans_lt (half_lt_self hε))

end GraphClustering.Recovery
end
