module

public import GraphRandomRule

/-! Step 7 of the path estimate. One independent string of fair bits
approximates every path interaction on the same fitted graph. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open scoped Classical ENNReal
namespace GraphClustering.Path.Color

/-- A common event for the graph, auxiliary indices, loadings and color bits.
The fit may be any function of the graph taking values in the parameter box.
The two failure terms concern the exceptional graphs and the conditional
color approximation, respectively. -/
theorem color_law {δ B₂ : ℝ} (hδ : 0 < δ) (hB : 0 < B₂) (hB' : B₂ < 1) (R M : ℝ) :
    ∃ k Pwr : ℕ, ∀ᶠ n : ℕ in atTop,
      BitProgram n (Basis.walkCutoff n B₂) k Pwr ∧
      ∀ (ℓ : ℕ) [NeZero ℓ] (P : Population ℓ) (θ : Graph n → Param ℓ),
        InBox δ R P.η → (∀ g, InBox δ R (θ g)) →
        ∃ U : Set (Vertex n ℓ × GraphRandom.Code n B₂ k), MeasurableSet U ∧
          1 - 2 * (n:ℝ)^(-M) ≤ ((Basis.walkLaw P θ).prod (GraphRandom.one n B₂ k)).real U ∧
          ∀ w ∈ U, Approx.Accurate (fromGraph (θ w.1.1.2.1) w.1.1.2.1 w.1.1.2.2)
            (bitDraws w.2) ∧ (∀ i, w.1.2 i ∈ Set.Icc (0:ℝ) 2) := by
  obtain ⟨b,k,j,h⟩ := polynomial_bit_approximation hδ R hB hB' M
  refine ⟨k,j,?_⟩
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*R^2/δ))] with n hh hsize
  let L := Basis.walkCutoff n B₂
  obtain ⟨ha,hb,hprogram⟩ := hh L (Basis.walkCutoff_spec n hB hB').2.2
  refine ⟨hprogram,?_⟩
  intro ℓ _ P θ hη hθ
  let _ := Basis.walkLaw_prob hδ hη hθ hsize
  let G := GraphRandom.refused (n := n) L (R^2/δ) ((n:ℝ)^b)
  let V := {v : Vertex n ℓ | v.1.2.1 ∈ G}
  have hV : MeasurableSet V := (Set.toFinite G).measurableSet.preimage
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
  let E := Vᶜ ∩ GraphRetain.bounded n ℓ
  have hE : MeasurableSet E := hV.compl.inter (GraphRetain.bounded_measurable n ℓ)
  have he : Basis.walkLaw P θ Eᶜ ≤ ENNReal.ofReal ((n:ℝ)^(-M)) := by
    apply GraphRetain.walk_retain hV.compl
    rw [probReal_compl_eq_one_sub hV]
    apply sub_le_sub_left
    rw [Basis.walkLaw_graph hδ hη hθ hsize G, GraphRandom.refused_avg]
    exact ha ℓ P.η P.τ hη P.interaction.le
  let T := {x : (Graph n × (Fin n → Fin ℓ)) × GraphRandom.Code n B₂ k |
    Approx.Accurate (fromGraph (θ x.1.1) x.1.1 x.1.2) (bitDraws x.2)}
  let f := fun w : Vertex n ℓ × GraphRandom.Code n B₂ k => (w.1.1.2,w.2)
  have hf : Measurable f := measurable_fst.fst.snd.prodMk measurable_snd
  let U := (E ×ˢ Set.univ) ∩ f ⁻¹' T
  have hU : MeasurableSet U :=
    (hE.prod MeasurableSet.univ).inter ((Set.toFinite T).measurableSet.preimage hf)
  refine ⟨U,hU,?_,fun _ hw => ⟨hw.2,hw.1.1.2⟩⟩
  rw [sub_le_comm, ← probReal_compl_eq_one_sub hU, measureReal_def,
    ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity),
    two_mul, ENNReal.ofReal_add (by positivity) (by positivity), Measure.prod_apply hU.compl]
  refine GraphRandom.integral_good _ _ hE he ?_ (fun _ => prob_le_one)
  intro v hv
  have hg : v.1.2.1 ∉ G := hv.1
  obtain ⟨hu,hg'⟩ := not_or.mp hg
  have hp := hb _ (not_not.mp hu) hg' ℓ _ (hθ v.1.2.1) v.1.2.2
  let C := {z : GraphRandom.Code n B₂ k |
    Approx.Accurate (fromGraph (θ v.1.2.1) v.1.2.1 v.1.2.2) (bitDraws z)}
  refine (measure_mono (t := Cᶜ) ?_).trans ?_
  · intro z hz hz'
    exact hz ⟨⟨hv,Set.mem_univ z⟩,hz'⟩
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), ← measureReal_def,
    GraphRandom.one, GraphRandom.fair_avg]
  simpa only [C,Approx.Accurate,Set.mem_compl_iff,Set.mem_ofPred_eq,
    not_forall,exists_prop,not_le] using hp

end GraphClustering.Path.Color
end
