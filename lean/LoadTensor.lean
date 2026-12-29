module

public import LoadTensorBase
public import CycleSmooth
public import Mathlib.MeasureTheory.Integral.Pi

/-! Comparison in total variation by tensorizing the one-network Hellinger affinity. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Real MeasureTheory ProbabilityTheory
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Replicate
open scoped ENNReal
namespace GraphClustering.LoadingPath

variable {ℓ n p m : ℕ}

section Densities

variable {X : Type} [MeasurableSpace X] {P Q μ : Measure X} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {f g : X → ℝ}

omit [IsProbabilityMeasure P] in
private theorem density_event (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (f x))) {s : Set X} (hs : MeasurableSet s) :
    (∫ x in s, f x ∂μ) = P.real s := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
    hf.aestronglyMeasurable, measureReal_def, hP, withDensity_apply _ hs]

private theorem density_integrable (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (f x))) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hi : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = P Set.univ := by
    rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0), hi, measure_univ]
  exact ENNReal.one_lt_top

private theorem density_unit (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (f x))) :
    (∫ x, f x ∂μ) = 1 := by
  simpa only [Measure.restrict_univ, probReal_univ] using
    density_event hf hf0 hP MeasurableSet.univ

private theorem hellinger_integral (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (f x)))
    (hQ : Q = μ.withDensity (fun x => ENNReal.ofReal (g x))) :
    Integrable (fun x => (√(f x) - √(g x)) ^ 2) μ ∧
    (∫ x, (√(f x) - √(g x)) ^ 2 ∂μ) = 2 - 2 * ∫ x, √(f x) * √(g x) ∂μ := by
  have hi := density_integrable hf hf0 hP
  have hj := density_integrable hg hg0 hQ
  have hij : Integrable (fun x => f x + g x) μ := hi.add hj
  have ha : Integrable (fun x => √(f x) * √(g x)) μ := by
    apply hij.mono' (by fun_prop)
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith only [sq_nonneg (√(f x) - √(g x)), Real.sq_sqrt (hf0 x),
      Real.sq_sqrt (hg0 x), hf0 x, hg0 x]
  have he (x : X) : (√(f x) - √(g x)) ^ 2 = f x + g x - 2 * (√(f x) * √(g x)) := by
    rw [sub_sq, Real.sq_sqrt (hf0 x), Real.sq_sqrt (hg0 x)]
    ring
  simp_rw [he]
  refine ⟨hij.sub (ha.const_mul 2), ?_⟩
  rw [integral_sub hij (ha.const_mul 2), integral_add hi hj, integral_const_mul,
    density_unit hf hf0 hP, density_unit hg hg0 hQ, one_add_one_eq_two]

private theorem pointwise_square (a b t : ℝ) :
    t / 2 * (a ^ 2 - b ^ 2) ≤ (a - b) ^ 2 + t ^ 2 / 8 * (a ^ 2 + b ^ 2) := by
  linarith only [sq_nonneg (a - b - t / 4 * (a + b)), sq_nonneg (t / 4 * (a - b))]

private theorem event_square (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (f x)))
    (hQ : Q = μ.withDensity (fun x => ENNReal.ofReal (g x))) {s : Set X} (hs : MeasurableSet s) :
    (P.real s - Q.real s) ^ 2 ≤ 4 * ∫ x, (√(f x) - √(g x)) ^ 2 ∂μ := by
  have hi := density_integrable hf hf0 hP
  have hj := density_integrable hg hg0 hQ
  have hij : Integrable (fun x => f x + g x) μ := hi.add hj
  have hh := (hellinger_integral hf hg hf0 hg0 hP hQ).1
  let t := P.real s - Q.real s
  have hx : t / 2 * t ≤ (∫ x, (√(f x) - √(g x)) ^ 2 ∂μ) + t ^ 2 / 8 * (1 + 1) := by
    calc
      _ = ∫ x in s, t / 2 * (f x - g x) ∂μ := by
        rw [integral_const_mul, integral_sub hi.integrableOn hj.integrableOn,
          density_event hf hf0 hP hs, density_event hg hg0 hQ hs]
      _ ≤ ∫ x in s, (√(f x) - √(g x)) ^ 2 + t ^ 2 / 8 * (f x + g x) ∂μ := by
        refine integral_mono (((hi.sub hj).integrableOn).const_mul _)
          ((hh.add (hij.const_mul _)).integrableOn) fun x => ?_
        simpa only [Real.sq_sqrt (hf0 x), Real.sq_sqrt (hg0 x)] using
          pointwise_square (√(f x)) (√(g x)) t
      _ ≤ ∫ x, (√(f x) - √(g x)) ^ 2 + t ^ 2 / 8 * (f x + g x) ∂μ := by
        apply setIntegral_le_integral (hh.add (hij.const_mul _))
        exact Filter.Eventually.of_forall fun x =>
          add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (add_nonneg (hf0 x) (hg0 x)))
      _ = _ := by
        rw [integral_add hh (hij.const_mul _), integral_const_mul, integral_add hi hj,
          density_unit hf hf0 hP, density_unit hg hg0 hQ]
  change t ^ 2 ≤ _
  linarith only [hx]

private theorem density_prod [SigmaFinite μ] (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (f x))) (m : ℕ) :
    iid m P = (iid m μ).withDensity (fun x => ENNReal.ofReal (∏ i, f (x i))) := by
  have h := pi_density (fun _ : Fin m => μ) (fun _ => P)
    (d := fun _ x => ENNReal.ofReal (f x)) (fun _ => hf.ennreal_ofReal)
    (fun _ s hs => by rw [hP, withDensity_apply _ hs])
  refine h.symm.trans ?_
  congr 1
  funext x
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => hf0 (x i))).symm

private theorem affinity_prod [SigmaFinite μ] (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (m : ℕ) :
    (∫ x, √(∏ i, f (x i)) * √(∏ i, g (x i)) ∂iid m μ) =
      (∫ x, √(f x) * √(g x) ∂μ) ^ m := by
  have hh := integral_fintype_prod_eq_pow (μ := μ) (ι := Fin m)
    (fun x => √(f x) * √(g x))
  rw [Fintype.card_fin] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [sqrt_prod univ (fun i _ => hf0 (x i)), sqrt_prod univ (fun i _ => hg0 (x i)),
    prod_mul_distrib]

/-- A comparison on arbitrary measurable events in a finite independent sample.
The integral is the squared Hellinger distance without a factor of one half. -/
theorem iid_event_bound [SigmaFinite μ] (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (f x)))
    (hQ : Q = μ.withDensity (fun x => ENNReal.ofReal (g x)))
    (m : ℕ) {s : Set (Fin m → X)} (hs : MeasurableSet s) :
    |(iid m P).real s - (iid m Q).real s| ≤
      2 * √(m : ℝ) * √(∫ x, (√(f x) - √(g x)) ^ 2 ∂μ) := by
  have hf' : Measurable (fun x : Fin m → X => ∏ i, f (x i)) :=
    measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  have hg' : Measurable (fun x : Fin m → X => ∏ i, g (x i)) :=
    measurable_fun_prod _ fun i _ => hg.comp (measurable_pi_apply i)
  have hf0' (x : Fin m → X) : 0 ≤ ∏ i, f (x i) := prod_nonneg fun i _ => hf0 (x i)
  have hg0' (x : Fin m → X) : 0 ≤ ∏ i, g (x i) := prod_nonneg fun i _ => hg0 (x i)
  have hP' := density_prod hf hf0 hP m
  have hQ' := density_prod hg hg0 hQ m
  have ht := event_square hf' hg' hf0' hg0' hP' hQ' hs
  rw [(hellinger_integral hf' hg' hf0' hg0' hP' hQ').2, affinity_prod hf0 hg0] at ht
  have hh : 0 ≤ ∫ x, √(f x) * √(g x) ∂μ := integral_nonneg fun _ => by positivity
  have hp := one_add_mul_le_pow (a := (∫ x, √(f x) * √(g x) ∂μ) - 1)
    (by linarith only [hh]) m
  rw [add_sub_cancel] at hp
  rw [mul_assoc, ← Real.sqrt_mul (show (0 : ℝ) ≤ m by positivity), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, (hellinger_integral hf hg hf0 hg0 hP hQ).2]
  linarith only [ht, hp]

end Densities

/-- Regroup a sequence of graph-feature pairs as a pair of arrays. -/
def pack (x : Fin m → Obs n p) : GraphSample.Data m n p :=
  (fun i => (x i).1, fun i => (x i).2)

theorem measurable_pack : Measurable (pack (m := m) (n := n) (p := p)) := by
  have hg : Measurable (fun x : Fin m → Obs n p => fun i => (x i).1) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hy : Measurable (fun x : Fin m → Obs n p => fun i => (x i).2) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).snd
  exact hg.prodMk hy

theorem pack_preserving (P : Population ℓ) (m n p : ℕ)
    [IsProbabilityMeasure (Likelihood.drawLaw P n p)] :
    MeasurePreserving pack (iid m (oneLaw P n p)) (GraphSample.law P m n p) := by
  have h₁ : MeasurePreserving (oneRead P)
      ((Likelihood.drawLaw P n p).prod (stdGaussian (Angular.Data n p))) (oneLaw P n p) :=
    ⟨measurable_oneRead P, rfl⟩
  have h₂ := (GraphSample.iid_pairs h₁ m).comp
    ((MeasurePreserving.id (iid m (Likelihood.drawLaw P n p))).prod (bundle_law m n p))
  refine ⟨measurable_pack, ?_⟩
  rw [← h₂.map_eq, Measure.map_map measurable_pack h₂.measurable]
  exact (GraphSample.observe_preserving P m n p).map_eq

/-- Apply the independent-sample comparison directly to the observed law, after
forgetting all latent variables and regrouping by observation type. -/
theorem tv_tensor {P Q : Population ℓ}
    [IsProbabilityMeasure (Likelihood.drawLaw P n p)]
    [IsProbabilityMeasure (Likelihood.drawLaw Q n p)] {μ : Measure (Obs n p)} [SigmaFinite μ]
    {f g : Obs n p → ℝ} (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hf' : oneLaw P n p = μ.withDensity (fun x => ENNReal.ofReal (f x)))
    (hg' : oneLaw Q n p = μ.withDensity (fun x => ENNReal.ofReal (g x))) (m : ℕ) :
    Cycle.eventTV (GraphSample.law P m n p) (GraphSample.law Q m n p) ≤
      2 * √(m : ℝ) * √(∫ x, (√(f x) - √(g x)) ^ 2 ∂μ) := by
  have : Nonempty {s : Set (GraphSample.Data m n p) // MeasurableSet s} :=
    ⟨∅, MeasurableSet.empty⟩
  refine ciSup_le fun s => ?_
  rw [← (pack_preserving P m n p).measureReal_preimage s.property.nullMeasurableSet,
    ← (pack_preserving Q m n p).measureReal_preimage s.property.nullMeasurableSet]
  exact iid_event_bound hf hg hf0 hg0 hf' hg' m (s.property.preimage measurable_pack)

end GraphClustering.LoadingPath
end
