module

public import UniformPosteriorRow

/-! The explicit arithmetic draws incur the same worst-case loss as the
exact-table version of the sampler. All observation laws are allowed. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace GraphClustering.UniformPosterior
open Degree Inference Replicate GraphSample
open GraphSample.BitPosterior (Word Bits N N_eq N_bounds q q_total q_nonneg words words_mass)
variable {ℓ n m p : ℕ} [NeZero ℓ]


def encode (u : Fin m → Seed n) : Bits m n := fun i j => cell n (u i j)

theorem encode_preserving (m n : ℕ) :
    MeasurePreserving encode (iid m (coins n)) (BitPosterior.law m n) :=
  iid_map (iid_map (cell_preserving n) n) m

def complete (F : Classes ℓ) (w : Data m n p × Bits m n) : GraphSearch.Obs m n p ℓ :=
  (fun i => (w.1.1 i, draw F (w.1.1 i) (w.2 i)),w.1.2)

theorem measurable_complete (F : Classes ℓ) :
    Measurable (complete (m := m) (n := n) (p := p) F) := by
  have h : Measurable (fun z : (Fin m → Graph n) × Bits m n =>
      fun i => (z.1 i,draw F (z.1 i) (z.2 i))) := measurable_of_countable _
  exact (h.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

theorem disagreement (F : Classes ℓ) (hn : Large (F.R+1) n) (y : Data m n p) :
    iid m (coins n) {u | complete F (y,encode u) ≠ GraphSample.complete F (y,u)} ≤ BitPosterior.cost m n ℓ := by
  let V (i : Fin m) (j : Fin n) :=
    {t | sample (weights F (y.1 i) j) (point (cell n t)) ≠ sample (row F (y.1 i) j) t}
  let E (i : Fin m) (j : Fin n) := (fun u : Fin m → Seed n => u i j) ⁻¹' V i j
  have hsub : {u | complete F (y,encode u) ≠ GraphSample.complete F (y,u)} ⊆ ⋃ i, ⋃ j, E i j := by
    intro u hu
    by_contra h
    have he (i : Fin m) : draw F (y.1 i) (encode u i) = GraphSample.draw F (y.1 i) (u i) := by
      funext j
      rw [draw_eq F hn]
      exact not_ne_iff.mp (fun hh => h (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,hh⟩⟩))
    exact hu (Prod.ext (funext fun i => Prod.ext rfl (he i)) rfl)
  have hle (i : Fin m) (j : Fin n) :
      iid m (coins n) (E i j) ≤ (ℓ:ℝ≥0∞) * ENNReal.ofReal (1 / (N n : ℝ)) := by
    obtain ⟨hr,ht,hc⟩ := weights_ok F hn (y.1 i) j
    have hm := measurable_sample (row_nonneg F (y.1 i) j) (row_total F (y.1 i) j)
    have hV : MeasurableSet (V i j) := (measurableSet_eq_fun
      ((measurable_sample hr ht).comp ((measurable_of_countable point).comp (cell_preserving n).measurable)) hm).compl
    have hpres : MeasurePreserving (fun u : Fin m → Seed n => u i j) (iid m (coins n)) unit :=
      (measurePreserving_eval (fun _ : Fin n => unit) j).comp
        (measurePreserving_eval (fun _ : Fin m => coins n) i)
    exact (hpres.measure_preimage hV.nullMeasurableSet).le.trans
      (sample_error n (row_nonneg F (y.1 i) j) (row_total F (y.1 i) j) hr ht hc)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le ..).trans
    ((sum_le_sum fun i _ => (measure_iUnion_fintype_le _ (E i)).trans
      (sum_le_sum fun j _ => hle i j)).trans_eq ?_))
  have hN : (0:ℝ) < N n := by exact_mod_cast NeZero.pos (N n)
  rw [BitPosterior.cost, ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp [mul_assoc, div_eq_mul_inv]

/-- Quantizing all posterior uniforms adds at most m n ℓ / N to the
probability of any measurable event about the completed data. -/
theorem transfer (F : Classes ℓ) (hn : Large (F.R+1) n) (μ : Measure (Data m n p)) [IsProbabilityMeasure μ]
    {E : Set (GraphSearch.Obs m n p ℓ)} (hE : MeasurableSet E) :
    (μ.prod (BitPosterior.law m n)) (complete F ⁻¹' E) ≤
      (μ.prod (iid m (coins n))) (GraphSample.complete F ⁻¹' E) + BitPosterior.cost m n ℓ := by
  have hp := (MeasurePreserving.id μ).prod (encode_preserving m n)
  have hv := measurable_complete F hE
  rw [← hp.measure_preimage hv.nullMeasurableSet,
    Measure.prod_apply (hp.measurable hv), Measure.prod_apply (GraphSample.measurable_complete F hE)]
  have he : Measurable (fun y => iid m (coins n) (Prod.mk y ⁻¹' (GraphSample.complete F ⁻¹' E))) :=
    measurable_measure_prodMk_left (GraphSample.measurable_complete F hE)
  rw [← show (∫⁻ _ : Data m n p, BitPosterior.cost m n ℓ ∂μ) = BitPosterior.cost m n ℓ by simp,
    ← lintegral_add_left he]
  refine lintegral_mono fun y => ?_
  let A := Prod.mk y ⁻¹' (GraphSample.complete F ⁻¹' E)
  let B := {u | complete F (y,encode u) ≠ GraphSample.complete F (y,u)}
  refine le_trans (measure_mono ?_) ((measure_union_le A B).trans
    (add_le_add le_rfl (disagreement F hn y)))
  intro u hu
  change complete F (y,encode u) ∈ E at hu
  by_cases h : complete F (y,encode u) = GraphSample.complete F (y,u)
  · exact Or.inl (show GraphSample.complete F (y,u) ∈ E from h ▸ hu)
  · exact Or.inr h


end GraphClustering.UniformPosterior
end
