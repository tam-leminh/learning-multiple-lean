module

public import PathBasisVertex

/-! Step 4 for the vertex experiment. Outside one graph-and-vertex
exception, every untruncated form is close to its truncated comparison
mean, for every bounded candidate tuple in the interaction window. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Basis

open MeasureTheory Filter Real Finset Degree PairTest

variable {ℓ n j L : ℕ} {δ R M t₀ B : ℝ} {η : Param ℓ}

/-- The first and second fluctuations, covering both trace and open forms
of any fixed order j. Powers use a constant tuple, while the mixed trace
uses the tuple of the two candidate matrices. The only stochastic inputs
are a sampler from the comparison law and the individual deletion estimates. -/
theorem uniform_forms [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) (hM : 0 < M) :
    ∃ b : ℕ, 0 < b ∧ ∀ (A B K : ℝ) (j : ℕ), 0 ≤ A → 0 ≤ K →
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η → |τ| ≤ 1 →
      ∀ (ν : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
        (L : ℕ) (t₀ : ℝ) (opened : Bool),
      (L:ℝ)+1 ≤ K * (1+log n) → 0 < t₀ →
      ∀ (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
        [∀ i, IsProbabilityMeasure (μ i)] (q : (∀ i, E i) → Vertex n ℓ),
      MeasurePreserving q (Measure.pi μ) (comparison n η τ ν) →
      BasisDeletion μ (fun r : Word j (degreeCutoff n) L => element opened η t₀ r ∘ q) b A →
      ∃ bad : Set (Vertex n ℓ), MeasurableSet bad ∧
        (vertexLaw n η τ ν).real bad ≤ 19 * (n:ℝ)^(-M) ∧
        ∀ v ∉ bad, ∀ e : Fin j → Candidate, (∀ i, Bounded t₀ B (e i)) →
          |statistic opened η L e v -
            ∫ y, statistic opened η L (fun i => truncate (degreeCutoff n) (e i)) y
              ∂comparison n η τ ν| ≤ scale n := by
  obtain ⟨b,hb,h⟩ := uniform_swap_tail (ℓ := ℓ) hδ hR hM
  refine ⟨b,hb,?_⟩
  intro A B K j hA hK
  let U := max B (B^2)
  have hU : 0 ≤ U := (sq_nonneg B).trans (le_max_right _ _)
  filter_upwards [h A (U^j) (K^j) (3*j) hA (by positivity) (by positivity),
    degree_truncation_rpow ℓ hδ R B M, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*R^2/δ))]
    with n htail hdeg hn hc
  intro η τ hη ht ν _ L t₀ opened hL ht₀ E _ μ _ q hq hdel
  have hD : (degreeCutoff n:ℝ) ≤ log n := Nat.floor_le (log_nonneg (by exact_mod_cast hn))
  have hcard := word_card_bound j hn hD hL
  obtain ⟨bad,hbad,hprob,hgood⟩ :=
    htail η τ hη ht (Vertex n ℓ) (conditional ν) (conditional_prob ν)
      (Word j (degreeCutoff n) L) (element opened η t₀) hcard (element_measurable _ _ _)
      E μ q hq hdel
  let low := {v : Vertex n ℓ | v.1.2.1 ∈ excluded n}
  have hlow : MeasurableSet low :=
    (measurable_snd.comp measurable_fst).fst (Set.to_countable _).measurableSet
  have hlo : (vertexLaw n η τ ν).real low ≤ (n:ℝ)^(-M) :=
    (excluded_real hδ hη ht hc ν).trans_le (hdeg η hη τ ht).1
  have : IsProbabilityMeasure (vertexLaw n η τ ν) := vertexLaw_prob hδ hη ht hc
  change (vertexLaw n η τ ν).real bad ≤ _ at hprob
  refine ⟨bad ∪ low,hbad.union hlow,
    (measureReal_union_le bad low).trans ((add_le_add hprob hlo).trans_eq (by ring)),?_⟩
  intro v hv e he
  have h₁ : v ∉ bad := fun hv' => hv (Or.inl hv')
  have h₂ : v.1.2.1 ∉ excluded n := fun hv' => hv (Or.inr hv')
  rw [untruncated opened η L e v h₂]
  simp only [statistic_expansion opened η (degreeCutoff n) L e ht₀]
  exact hgood v h₁ (coeff e t₀) (coeff_bound ht₀ he)

theorem statistic_open (η : Param ℓ) (L j : ℕ) (e : Candidate) (v : Vertex n ℓ) :
    statistic true η L (fun _ : Fin j => e) v =
      form ((Path.raw (dataAt η v) L e)^j) (vertexSignal v.1.1 v.2) := by
  rw [statistic, chain_const]
  rfl

theorem statistic_trace (η : Param ℓ) (L j : ℕ) (e : Candidate) (v : Vertex n ℓ) :
    statistic false η L (fun _ : Fin j => e) v =
      ((Path.raw (dataAt η v) L e)^j).trace / n := by
  rw [statistic, chain_const]
  rfl

theorem statistic_mixed (η : Param ℓ) (L : ℕ) (e e' : Candidate) (v : Vertex n ℓ) :
    statistic false η L ![e,e'] v =
      innerTrace (Path.raw (dataAt η v) L e) (Path.raw (dataAt η v) L e') := by
  rw [statistic]
  have hp : chain (fun i => Path.raw (dataAt η v) L (![e,e'] i)) =
      Path.raw (dataAt η v) L e * Path.raw (dataAt η v) L e' := by
    simp [chain, List.ofFn_succ]
  rw [hp]
  rfl

/-- The five families used in the raw bounds of (46) and Step 5. -/
def orders : Finset (Bool × ℕ) :=
  {(true,1), (true,2), (true,4), (false,2), (false,4)}

theorem uniform_five [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) (hM : 0 < M) :
    ∃ b : ℕ, 0 < b ∧ ∀ A B K : ℝ, 0 ≤ A → 0 ≤ K →
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η → |τ| ≤ 1 →
      ∀ (ν : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
        (L : ℕ) (t₀ : ℝ), (L:ℝ)+1 ≤ K * (1+log n) → 0 < t₀ →
      ∀ (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
        [∀ i, IsProbabilityMeasure (μ i)] (q : (∀ i, E i) → Vertex n ℓ),
      MeasurePreserving q (Measure.pi μ) (comparison n η τ ν) →
      (∀ z ∈ orders, BasisDeletion μ
        (fun r : Word z.2 (degreeCutoff n) L => element z.1 η t₀ r ∘ q) b A) →
      ∃ bad : Set (Vertex n ℓ), MeasurableSet bad ∧
        (vertexLaw n η τ ν).real bad ≤ 95 * (n:ℝ)^(-M) ∧
        ∀ v ∉ bad, ∀ z ∈ orders, ∀ e : Fin z.2 → Candidate, (∀ i, Bounded t₀ B (e i)) →
          |statistic z.1 η L e v -
            ∫ y, statistic z.1 η L (fun i => truncate (degreeCutoff n) (e i)) y
              ∂comparison n η τ ν| ≤ scale n := by
  obtain ⟨b,hb,hform⟩ := uniform_forms (ℓ := ℓ) hδ hR hM
  refine ⟨b,hb,?_⟩
  intro A B K hA hK
  have hall := (eventually_all_finite orders.finite_toSet).mpr
    (fun z _ => hform A B K z.2 hA hK)
  filter_upwards [hall, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*R^2/δ))] with n h hc
  intro η τ hη ht ν _ L t₀ hL ht₀ E _ μ _ q hq hdel
  have : IsProbabilityMeasure (vertexLaw n η τ ν) := vertexLaw_prob hδ hη ht hc
  have heach := fun z hz => h z hz η τ hη ht ν L t₀ z.1 hL ht₀ E μ q hq (hdel z hz)
  choose! bad hbad hsize hgood using heach
  refine ⟨⋃ z ∈ orders, bad z, MeasurableSet.biUnion orders.countable_toSet hbad,?_,?_⟩
  · apply (measureReal_biUnion_finset_le orders bad).trans
    apply (sum_le_sum (s := orders) hsize).trans_eq
    rw [sum_const, nsmul_eq_mul, show orders.card = 5 by decide, Nat.cast_ofNat]
    ring
  · intro v hv z hz
    exact hgood z hz v fun hx => hv (Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,hx⟩⟩)

end GraphClustering.Path.Basis
end
