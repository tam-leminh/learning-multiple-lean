module

public import LocalMatrix
public import FixedDirection
public import PathMatrixMeasurable

/-! The high-probability event used before averaging over independent
feature noise. Only the graph, loadings and Gaussian direction enter. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory Filter GraphClustering.Degree GraphClustering.Cycle GraphClustering.PairTest
open scoped Topology

namespace GraphClustering.LocalLaw

variable {ℓ n : ℕ} {δ R D : ℝ} {η : Param ℓ} {e : Triple ℓ} {b : Fin ℓ → Measure ℝ}

/-- A common event for all scores through order M. -/
def fixedGood (M n p : ℕ) (s : Finset Atom) (w : Atom → ℝ) (ν A Z ε : ℝ) : Set (Info n p ℓ) :=
  {x | Path.Upper x.1.1.2.1 ∧ (∀ i, x.1.2 i ≤ 2) ∧
    |ν * Path.form (localMatrix s w x.1.1.2.1) (loadingVector x.1) - A| ≤ ε ∧
    Path.Z (localMatrix s w x.1.1.2.1) ≤ Z + ε ∧ x.2 ∈ fixedDirection M n p ε}

private lemma measurable_upper :
    MeasurableSet {v : Vertex n ℓ | Path.Upper v.1.2.1} := by
  apply Path.measurable_loading_fibers
  intro x g h
  by_cases hu : Path.Upper g <;> simp [hu]

theorem fixedGood_measurable (M n p : ℕ) (s : Finset Atom) (w : Atom → ℝ) (ν A Z ε : ℝ) :
    MeasurableSet (fixedGood (ℓ := ℓ) M n p s w ν A Z ε) := by
  have hb : MeasurableSet {v : Vertex n ℓ | ∀ i, v.2 i ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hf : MeasurableSet {v : Vertex n ℓ |
      |ν * Path.form (localMatrix s w v.1.2.1) (loadingVector v) - A| ≤ ε} := by
    apply Path.measurable_loading_fibers
    intro x g h
    have hx := Path.continuous_vertexSignal x
    have hform : Continuous (fun z => Path.form (localMatrix s w g) (Path.vertexSignal x z)) :=
      hx.dotProduct (continuous_const.matrix_mulVec hx)
    exact isClosed_le ((continuous_const.mul hform).sub continuous_const).abs continuous_const
  have hz : MeasurableSet {v : Vertex n ℓ | Path.Z (localMatrix s w v.1.2.1) ≤ Z + ε} := by
    apply Path.measurable_loading_fibers
    intro x g h
    by_cases ht : Path.Z (localMatrix s w g) ≤ Z + ε <;> simp [ht]
  exact (measurable_upper.preimage measurable_fst).inter
    ((hb.preimage measurable_fst).inter ((hf.preimage measurable_fst).inter
      ((hz.preimage measurable_fst).inter ((fixedDirection_measurable M n p ε).preimage measurable_snd))))

/-- The finite graph marginal cannot have edges below or on its diagonal. -/
private lemma upper_ae (η : Param ℓ) (τ : ℝ) (b : Fin ℓ → Measure ℝ) :
    ∀ᵐ v ∂vertexLaw n η τ b, Path.Upper v.1.2.1 := by
  rw [ae_iff]
  have hm : MeasurableSet {v : Vertex n ℓ | ¬Path.Upper v.1.2.1} := measurable_upper.compl
  rw [vertexLaw_apply hm]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun g _ =>
    Finset.sum_eq_zero fun h _ => ?_
  by_cases hu : Path.Upper g
  · simp [hu]
  · have hp := not_ne_iff.mp (mt (Path.graph_support η τ x g) hu)
    simp [Path.jointMass, hp]

variable [NeZero ℓ] [∀ i, IsProbabilityMeasure (b i)]

private lemma fixedGood_bound (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hn : 2 * R^2 / δ ≤ (n:ℝ)) (M p : ℕ)
    (s : Finset Atom) (w : Atom → ℝ) (ν A Z ε : ℝ) :
    ((vertexLaw n η e.2.2 b).prod (noise (Fin p))).real (fixedGood M n p s w ν A Z ε)ᶜ ≤
      (vertexLaw n η e.2.2 b).real
        {v | ε < |ν * Path.form (localMatrix s w v.1.2.1) (loadingVector v) - A|} +
      (vertexLaw n η e.2.2 b).real {v | Z + ε < Path.Z (localMatrix s w v.1.2.1)} +
      (noise (Fin p)).real (fixedDirection M n p ε)ᶜ := by
  let μ := vertexLaw n η e.2.2 b
  let γ := noise (Fin p)
  have : IsProbabilityMeasure μ := vertexLaw_prob hδ hη ht hn
  have : IsProbabilityMeasure γ := by unfold γ noise; infer_instance
  let L := {v : Vertex n ℓ | ¬ (Path.Upper v.1.2.1 ∧ ∀ i, v.2 i ≤ 2)}
  let U := {v : Vertex n ℓ | ε < |ν * Path.form (localMatrix s w v.1.2.1) (loadingVector v) - A|}
  let T := {v : Vertex n ℓ | Z + ε < Path.Z (localMatrix s w v.1.2.1)}
  let J := (fixedDirection M n p ε)ᶜ
  have hL : μ L = 0 := by
    apply ae_iff.mp
    filter_upwards [upper_ae (n := n) η e.2.2 b, vertexLaw_support η e.2.2 hb.1] with v hu hv
    exact ⟨hu, fun i => (hv i).2⟩
  have hs : (fixedGood (ℓ := ℓ) M n p s w ν A Z ε)ᶜ ⊆
      ((L ∪ (U ∪ T)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ J) := by
    rintro ⟨v,u⟩ bad
    by_cases h1 : v ∈ L
    · exact Or.inl ⟨Or.inl h1, Set.mem_univ _⟩
    by_cases h2 : v ∈ U
    · exact Or.inl ⟨Or.inr (Or.inl h2), Set.mem_univ _⟩
    by_cases h3 : v ∈ T
    · exact Or.inl ⟨Or.inr (Or.inr h3), Set.mem_univ _⟩
    obtain ⟨hu,hv⟩ := not_not.mp (show ¬¬(Path.Upper v.1.2.1 ∧ ∀ i, v.2 i ≤ 2) from h1)
    exact Or.inr ⟨Set.mem_univ _, fun h4 => bad ⟨hu,hv,le_of_not_gt h2,le_of_not_gt h3,h4⟩⟩
  change (μ.prod γ).real _ ≤ μ.real U + μ.real T + γ.real J
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, one_mul, mul_one]
  apply add_le_add_left
  refine (measureReal_union_le _ _).trans ?_
  rw [show μ.real L = 0 by rw [measureReal_def, hL]; rfl, zero_add]
  exact measureReal_union_le _ _

/-- If the signal converges and the trace is asymptotically bounded from
above, the failure probability tends to zero under the full information law. -/
theorem fixedGood_failure {p : ℕ → ℕ} (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (M : ℕ) (s : Finset Atom) (w : Atom → ℝ) (ν A Z ε : ℝ)
    (hε : 0 < ε) (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ D * p n ∧ (p n : ℝ) ≤ D*n)
    (hform : Converges (fun n => vertexLaw n η e.2.2 b)
      (fun _ v => ν * Path.form (localMatrix s w v.1.2.1) (loadingVector v)) A)
    (hZ : Tendsto (fun n => (vertexLaw n η e.2.2 b).real
      {v | Z + ε < Path.Z (localMatrix s w v.1.2.1)}) atTop (𝓝 0)) :
    Tendsto (fun n => ((vertexLaw n η e.2.2 b).prod (noise (Fin (p n)))).real
      (fixedGood M n (p n) s w ν A Z ε)ᶜ) atTop (𝓝 0) := by
  have h := ((hform ε hε).add hZ).add (fixedDirection_failure M hε hd)
  rw [zero_add, zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*R^2/δ))] with n hn
  exact fixedGood_bound hδ hη ht hb hn M (p n) s w ν A Z ε

end GraphClustering.LocalLaw
end
