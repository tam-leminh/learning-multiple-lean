module

public import PairExperiment

/-! Diagonal selection of measurable tests and removal of the auxiliary draws. -/

@[expose] public section
noncomputable section

namespace GraphClustering.LocalLaw

open Filter Topology MeasureTheory

private theorem diagonal_choice {A : ℕ → Type} [∀ n, Nonempty (A n)]
    (f : ∀ n, A n → ℝ) (hf : ∀ n a, 0 ≤ f n a)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ a, f n a ≤ ε) :
    ∃ a : ∀ n, A n, Tendsto (fun n => f n (a n)) atTop (𝓝 0) := by
  have choice (n : ℕ) : ∃ a, f n a < (⨅ b, f n b) + 1 / ((n : ℝ) + 1) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose a ha using choice
  refine ⟨a, tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun n =>
    hx.trans_le (hf n _), ?_⟩⟩
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h (ε / 2) (half_pos hε), ht.eventually (gt_mem_nhds (half_pos hε))]
    with n hn ht'
  obtain ⟨b, hb⟩ := hn
  have hbd : BddBelow (Set.range (f n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact hf n c
  exact (ha n).trans_le ((add_le_add ((ciInf_le hbd b).trans hb) ht'.le).trans_eq
    (add_halves ε))

variable {p : ℕ → ℕ} {ℓ : ℕ}

/-- If every positive tolerance works eventually, a single sequence of
measurable tests has both errors tending to zero. -/
theorem diagonal_test
    (μ ν : ∀ n, Measure (PairTest.Observation n (p n) ℓ))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ E : Set (PairTest.Observation n (p n) ℓ),
      MeasurableSet E ∧ (∀ g u u' y, ((g,u),y) ∈ E ↔ ((g,u'),y) ∈ E) ∧
      (μ n).real Eᶜ ≤ ε ∧ (ν n).real E ≤ ε) :
    ∃ E : ∀ n, Set (PairTest.Observation n (p n) ℓ),
      (∀ n, MeasurableSet (E n)) ∧
      (∀ n g u u' y, ((g,u),y) ∈ E n ↔ ((g,u'),y) ∈ E n) ∧
      Tendsto (fun n => (μ n).real (E n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => (ν n).real (E n)) atTop (𝓝 0) := by
  let A := fun n => {E : Set (PairTest.Observation n (p n) ℓ) //
    MeasurableSet E ∧ ∀ g u u' y, ((g,u),y) ∈ E ↔ ((g,u'),y) ∈ E}
  let _ : ∀ n, Nonempty (A n) := fun _ => ⟨∅, MeasurableSet.empty, by simp⟩
  let f := fun n (E : A n) => max ((μ n).real E.valᶜ) ((ν n).real E.val)
  have hf : ∀ n (E : A n), 0 ≤ f n E :=
    fun _ _ => measureReal_nonneg.trans (le_max_left _ _)
  have hh (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ E : A n, f n E ≤ ε := by
    filter_upwards [h ε hε] with n hn
    obtain ⟨E, hm, hi, hμ, hν⟩ := hn
    exact ⟨⟨E, hm, hi⟩, max_le hμ hν⟩
  obtain ⟨E, hE⟩ := diagonal_choice f hf hh
  exact ⟨fun n => (E n).val, fun n => (E n).property.1, fun n => (E n).property.2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
      (fun _ => measureReal_nonneg) (fun _ => le_max_left _ _),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
      (fun _ => measureReal_nonneg) (fun _ => le_max_right _ _)⟩

/-- The graph and the observed feature entries. -/
def eraseAux {n q : ℕ} (o : PairTest.Observation n q ℓ) :
    Degree.Graph n × PairTest.Entries n q := (o.1.1, o.2)

theorem measurable_eraseAux {n q : ℕ} :
    Measurable (eraseAux (n := n) (q := q) (ℓ := ℓ)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

variable [NeZero ℓ]

/-- Every auxiliary-invariant event is the pullback of a measurable event
on the observed graph and entries. Both errors are preserved for every n. -/
theorem erase_auxiliaries
    (μ ν : ∀ n, Measure (PairTest.Observation n (p n) ℓ))
    (E : ∀ n, Set (PairTest.Observation n (p n) ℓ))
    (hmeas : ∀ n, MeasurableSet (E n))
    (hinv : ∀ n g u u' y, ((g,u),y) ∈ E n ↔ ((g,u'),y) ∈ E n)
    (hμ : Tendsto (fun n => (μ n).real (E n)ᶜ) atTop (𝓝 0))
    (hν : Tendsto (fun n => (ν n).real (E n)) atTop (𝓝 0)) :
    ∃ F : ∀ n, Set (Degree.Graph n × PairTest.Entries n (p n)),
      (∀ n, MeasurableSet (F n)) ∧
      Tendsto (fun n => ((μ n).map eraseAux).real (F n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => ((ν n).map eraseAux).real (F n)) atTop (𝓝 0) := by
  let insertAux := fun n (o : Degree.Graph n × PairTest.Entries n (p n)) =>
    ((o.1, fun _ : Fin n => (0 : Fin ℓ)), o.2)
  let F := fun n => insertAux n ⁻¹' E n
  have hm (n) : MeasurableSet (F n) := (hmeas n).preimage
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have he (n) : eraseAux (ℓ := ℓ) ⁻¹' F n = E n := by
    ext o
    exact hinv n o.1.1 (fun _ => 0) o.1.2 o.2
  refine ⟨F, hm, hμ.congr' (Eventually.of_forall fun n => ?_),
    hν.congr' (Eventually.of_forall fun n => ?_)⟩
  · simp only [Measure.real, Measure.map_apply measurable_eraseAux (hm n).compl,
      Set.preimage_compl, he]
  · simp only [Measure.real, Measure.map_apply measurable_eraseAux (hm n), he]

/-- A single consistent decision rule using only the graph and features. -/
theorem diagonal_observable_test
    (μ ν : ∀ n, Measure (PairTest.Observation n (p n) ℓ))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ E : Set (PairTest.Observation n (p n) ℓ),
      MeasurableSet E ∧ (∀ g u u' y, ((g,u),y) ∈ E ↔ ((g,u'),y) ∈ E) ∧
      (μ n).real Eᶜ ≤ ε ∧ (ν n).real E ≤ ε) :
    ∃ F : ∀ n, Set (Degree.Graph n × PairTest.Entries n (p n)),
      (∀ n, MeasurableSet (F n)) ∧
      Tendsto (fun n => ((μ n).map eraseAux).real (F n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => ((ν n).map eraseAux).real (F n)) atTop (𝓝 0) := by
  obtain ⟨E, hm, hi, hμ, hν⟩ := diagonal_test μ ν h
  exact erase_auxiliaries μ ν E hm hi hμ hν

end GraphClustering.LocalLaw
end
