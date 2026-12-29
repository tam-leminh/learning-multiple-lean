module

public import TrialRaw

/-! The one-network observation is completed from finitely many fair bits.
Only posterior quantization costs probability. The analysis conditions on
the actual color bits as well as the fitted vertex sample and direction. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.TrialSearch

open MeasureTheory ProbabilityTheory Degree LocalLaw Inference
open scoped ENNReal

private theorem extend_event {A B T X : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace T] [MeasurableSpace X]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    (ρ : Measure T) [IsProbabilityMeasure ρ]
    {f : A → X} {g : B → X} {c : ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ S : Set X, MeasurableSet S → μ (f ⁻¹' S) ≤ ν (g ⁻¹' S) + c)
    {H : Set (X × T)} (hH : MeasurableSet H) :
    (μ.prod ρ) (Prod.map f id ⁻¹' H) ≤ (ν.prod ρ) (Prod.map g id ⁻¹' H) + c := by
  have hm := hH.preimage (hg.prodMap measurable_id)
  rw [Measure.prod_apply_symm (hH.preimage (hf.prodMap measurable_id)),
    Measure.prod_apply_symm hm]
  rw [← show (∫⁻ _ : T, c ∂ρ) = c by simp,
    ← lintegral_add_left (measurable_measure_prodMk_right hm)]
  exact lintegral_mono fun t => h ((fun x => (x,t)) ⁻¹' H)
    (hH.preimage (measurable_id.prodMk measurable_const))

private theorem shuffle4 {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1,z.2.1),z.1.2,z.2.2))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := (measurePreserving_prodAssoc (a.prod b) c d).symm _
  have h₂ := ((GraphSample.shuffle_preserving a b c).prod (MeasurePreserving.id d)).comp h₁
  exact (measurePreserving_prodAssoc (a.prod c) b d).comp h₂

variable {ℓ n p k : ℕ} {B₂ δ R : ℝ} {P : Population ℓ}

theorem measurable_display (P : Population ℓ) :
    Measurable (Function.uncurry (display (n := n) (p := p) (k := k) (B₂ := B₂) P)) := by
  have hx : Measurable (fun d : Base ℓ n p k B₂ =>
      (d.1.1, d.1.2.1.1, d.1.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.fst.prodMk measurable_fst.snd.snd)
  have hm := (Replicate.mgraphSignal (n := n) (p := p) P).comp hx
  exact measurable_fst.fst.snd.fst.snd.prodMk
    (measurable_fst.snd.prodMk
      ((measurable_snd.fst.add (hm.comp measurable_fst)).prodMk measurable_snd.snd))

private abbrev Other (ℓ n p k : ℕ) (B₂ : ℝ) := GraphRandom.Code n B₂ k × TrialRandom ℓ n p

private def read (w : GraphSearch.Obs 1 n p ℓ × Other ℓ n p k B₂) : View ℓ n p k B₂ :=
  (w.1.1 0,w.2.1,w.1.2 0,w.2.2)

private theorem measurable_read :
    Measurable (read (ℓ := ℓ) (n := n) (p := p) (k := k) (B₂ := B₂)) :=
  ((measurable_pi_apply 0).comp measurable_fst.fst).prodMk
    (measurable_snd.fst.prodMk
      (((measurable_pi_apply 0).comp measurable_fst.snd).prodMk measurable_snd.snd))

private abbrev Draws (ℓ n p : ℕ) :=
  GraphSample.Sources 1 n p ℓ × Cycle.ScaleData.Sample 1 n p

private def unpack (z : Draws ℓ n p × Other ℓ n p k B₂) :
    Base ℓ n p k B₂ × Extra ℓ n p :=
  ((z.1.1 0,z.2.1), WithLp.toLp 2 (z.1.2 0),z.2.2)

private theorem read_display (P : Population ℓ) (z : Draws ℓ n p × Other ℓ n p k B₂) :
    read (Prod.map (Function.uncurry (GraphSample.display P)) id z) =
      Function.uncurry (display P) (unpack z) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  ext ij
  change z.1.2 0 ij + _ = z.1.2 0 ij +
    Likelihood.signal P (z.1.1 0).1 (z.1.1 0).2.1.1 (z.1.1 0).2.2 ij
  rw [GraphSample.shift_eq]

variable [NeZero ℓ]

private theorem unpack_preserving (F : Classes ℓ) (P : Population ℓ)
    [IsProbabilityMeasure (Path.Basis.walkLaw P (CandidateNet.fit F) (n := n))] :
    MeasurePreserving unpack
      (((Replicate.iid 1 (GraphSample.fitted F P n p)).prod (Cycle.ScaleData.law 1 n p)).prod
        ((GraphRandom.one n B₂ k).prod (randomLaw ℓ n p)))
      ((baseLaw F P n p k B₂).prod (extraLaw ℓ n p)) := by
  have : IsProbabilityMeasure (GraphSample.fitted F P n p) := by
    unfold GraphSample.fitted
    infer_instance
  have hv := measurePreserving_eval (fun _ : Fin 1 => GraphSample.fitted F P n p) 0
  have hz := (measurePreserving_eval
    (fun _ : Fin 1 => stdGaussian (Angular.Data n p)) 0).comp (Replicate.bundle_law 1 n p)
  have hp := (hv.prod hz).prod
    (MeasurePreserving.id ((GraphRandom.one n B₂ k).prod (randomLaw ℓ n p)))
  exact (shuffle4 (GraphSample.fitted F P n p) (stdGaussian (Angular.Data n p))
    (GraphRandom.one n B₂ k) (randomLaw ℓ n p)).comp hp

/-- Compare the implemented finite posterior words with the exact fitted
draw, preserving the joint law of the features, all color bits and starts. -/
theorem complete_le (F : Classes ℓ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 4*R^2/δ ≤ n) [IsProbabilityMeasure (Path.Basis.walkLaw P (CandidateNet.fit F) (n := n))]
    {E : Set (View ℓ n p k B₂)} (hE : MeasurableSet E) :
    ((GraphSample.law P 1 n p).prod (seedLaw ℓ n p k B₂)) (complete F ⁻¹' E) ≤
      ((baseLaw F P n p k B₂).prod (extraLaw ℓ n p))
        (Function.uncurry (display P) ⁻¹' E) + GraphSample.BitPosterior.cost 1 n ℓ := by
  have := GraphSample.original_prob P p hδ hη hn
  have := GraphSample.graph_prob P 1 n p
  have : IsProbabilityMeasure (GraphSample.fitted F P n p) := by
    unfold GraphSample.fitted
    infer_instance
  have : IsProbabilityMeasure (Cycle.ScaleData.law 1 n p) :=
    Coupling.blocks_prob (Fin 1) n (Fin p)
  let μ := (GraphSample.law P 1 n p).prod (GraphSample.BitPosterior.law 1 n)
  let ν := (Replicate.iid 1 (GraphSample.fitted F P n p)).prod (Cycle.ScaleData.law 1 n p)
  let ρ := (GraphRandom.one n B₂ k).prod (randomLaw ℓ n p)
  have hcmp (S : Set (GraphSearch.Obs 1 n p ℓ)) (hS : MeasurableSet S) :
      μ (GraphSample.BitPosterior.complete F ⁻¹' S) ≤
        ν (Function.uncurry (GraphSample.display P) ⁻¹' S) + GraphSample.BitPosterior.cost 1 n ℓ := by
    refine (GraphSample.BitPosterior.transfer F (GraphSample.law P 1 n p) hS).trans ?_
    unfold ν
    rw [GraphSample.average F hδ hη hn hS,
      Measure.prod_apply (hS.preimage (GraphSample.measurable_display P))]
    exact le_rfl
  have he := extend_event ρ (GraphSample.BitPosterior.measurable_complete F)
    (GraphSample.measurable_display P) hcmp (hE.preimage measurable_read)
  have hp := measurePreserving_prodAssoc (GraphSample.law P 1 n p)
    (GraphSample.BitPosterior.law 1 n) ρ
  have hq := unpack_preserving (n := n) (p := p) (k := k) (B₂ := B₂) F P
  rw [seedLaw, ← hp.measure_preimage (hE.preimage (measurable_complete F)).nullMeasurableSet,
    ← hq.measure_preimage (hE.preimage (measurable_display P)).nullMeasurableSet]
  have hh : unpack ⁻¹' (Function.uncurry (display P) ⁻¹' E) =
      Prod.map (Function.uncurry (GraphSample.display P)) id ⁻¹' (read ⁻¹' E) := by
    ext z
    simp only [Set.mem_preimage,read_display]
  rw [hh]
  exact he

/-- It suffices to remove one bad set of fitted vertices, directions
and color bits, then control every remaining conditional trial experiment. -/
theorem transfer (F : Classes ℓ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 4*R^2/δ ≤ n) [IsProbabilityMeasure (Path.Basis.walkLaw P (CandidateNet.fit F) (n := n))]
    {E : Set (View ℓ n p k B₂)} (hE : MeasurableSet E)
    {G : Set (Base ℓ n p k B₂)} (hG : MeasurableSet G)
    {c ε : ℝ≥0∞} (hg : baseLaw F P n p k B₂ Gᶜ ≤ c)
    (hbad : ∀ d ∈ G, extraLaw ℓ n p (display P d ⁻¹' E) ≤ ε) :
    ((GraphSample.law P 1 n p).prod (seedLaw ℓ n p k B₂)) (complete F ⁻¹' E) ≤
      c + ε + GraphSample.BitPosterior.cost 1 n ℓ := by
  refine (complete_le F hδ hη hn hE).trans (add_le_add_left ?_ _)
  rw [Measure.prod_apply (hE.preimage (measurable_display P))]
  calc
    _ ≤ ∫⁻ d, Gᶜ.indicator 1 d + ε ∂baseLaw F P n p k B₂ := by
      refine lintegral_mono fun d => ?_
      by_cases hd : d ∈ G
      · exact (hbad d hd).trans le_add_self
      · rw [Set.indicator_of_mem hd,Pi.one_apply]
        exact prob_le_one.trans le_self_add
    _ = baseLaw F P n p k B₂ Gᶜ + ε := by
      rw [lintegral_add_left (measurable_one.indicator hG.compl),
        lintegral_indicator_one hG.compl,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := add_le_add_left hg _

end GraphClustering.TrialSearch
end
