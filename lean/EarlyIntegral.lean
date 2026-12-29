module

public import EarlyPrice

/-! The interval bound on an observable event for the actual estimator and its seed. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}
variable {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R] {Q : Measure Ω}
variable {L : Θ × Ω → ℝ≥0∞} {U : Set Ω} {ι : Type}


def favorable (U : Set Ω) (f : Estimator Ω) (a ε : ℝ) : Set (Ω × f.seed) :=
  {w | w.1 ∈ U ∧ |f.output w - a| ≤ ε}

def charge (Q : Measure Ω) (L : Θ × Ω → ℝ≥0∞) (c : Θ → ℝ) (ε : ℝ)
    (U : Set Ω) (f : Estimator Ω) (x : Θ) : ℝ≥0∞ :=
  ((Q ⊗ₘ f.random).withDensity (fun w => L (x,w.1))) (favorable U f (c x) ε)

theorem measurable_favorable (hU : MeasurableSet U) (f : Estimator Ω) (a ε : ℝ) :
    MeasurableSet (favorable U f a ε) :=
  (hU.preimage measurable_fst).inter
    (measurableSet_le (continuous_abs.measurable.comp (f.measurable.sub_const a))
      measurable_const)

theorem measurable_charge (Q : Measure Ω) [IsProbabilityMeasure Q] (hL : Measurable L)
    (hc : Measurable c) (ε : ℝ) (hU : MeasurableSet U) (f : Estimator Ω) :
    Measurable (charge Q L c ε U f) := by
  have hm : MeasurableSet {w : Θ × Ω × f.seed | w.2 ∈ favorable U f (c w.1) ε} :=
    (hU.preimage measurable_snd.fst).inter
      (measurableSet_le (continuous_abs.measurable.comp
        ((f.measurable.comp measurable_snd).sub (hc.comp measurable_fst))) measurable_const)
  have h := ((hL.comp (measurable_fst.prodMk measurable_snd.fst)).indicator hm).lintegral_prod_right'
    (ν := Q ⊗ₘ f.random)
  convert h using 1
  funext x
  rw [charge,withDensity_apply _ (measurable_favorable hU f _ _),
    ← lintegral_indicator (measurable_favorable hU f _ _)]
  rfl

theorem charge_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    (hL : Measurable L) (hc : Measurable c) (he : 0 < ε) (hU : MeasurableSet U)
    (B : IntervalPartition ι ε) (f : Estimator Ω) :
    (∫⁻ x, charge Q L c ε U f x ∂μ) ≤
      (4 * Q U * total Q (B.likelihood μ c L)) ^ (1 / (2:ℝ)) := by
  let F : Θ × (Ω × f.seed) → ℝ≥0∞ := fun w => L (w.1,w.2.1)
  have hm : Measurable F := hL.comp (measurable_fst.prodMk measurable_snd.fst)
  have h := restricted_interval_bound («π» := μ) (Q := Q ⊗ₘ f.random) B he
    (fun x => (Q ⊗ₘ f.random).withDensity (fun w => F (x,w))) (fun _ => Set.univ)
    (obs := fun _ => id) (fun _ => measurable_id) hm (fun _ => by simp) hc f.measurable
    (hU.preimage measurable_fst)
  rw [← seed_total hL B c f.random]
  simp only [Set.preimage_id,Set.inter_univ,← Measure.fst_apply hU,Measure.fst_compProd] at h
  exact h

def seeded (E : Experiment G X n p) (f : Estimator (View G m n p)) :=
  sampling E m ⊗ₘ f.random.comap (Few.observe E) mobserve

def jointEvent (E : Experiment G X n p) (a ε : ℝ) (U : Set (View G m n p))
    (f : Estimator (View G m n p)) (D : Set (Draw G X m n p)) :=
  Prod.map (Few.observe E) id ⁻¹' favorable U f a ε ∩ Prod.fst ⁻¹' D

def success (E : Experiment G X n p) (a ε : ℝ) (f : Estimator (View G m n p))
    (D : Set (Draw G X m n p)) :=
  seeded E f (jointEvent E a ε Set.univ f D)

theorem seeded_fst (E : Experiment G X n p) (f : Estimator (View G m n p))
    [IsProbabilityMeasure (sampling E m)] {D : Set (Draw G X m n p)} (hD : MeasurableSet D) :
    seeded E f (Prod.fst ⁻¹' D) = sampling E m D := by
  rw [seeded, ← Measure.fst_apply hD,Measure.fst_compProd]

variable [Fintype G] [MeasurableSingletonClass G]

theorem seeded_charge (h : E.Kept m t l A ξ) (hq : E.context = q)
    [IsProbabilityMeasure q] (κ : ℕ → ℝ)
    {U : Set (View G m n p)} (hU : MeasurableSet U)
    (a ε : ℝ) (f : Estimator (View G m n p)) :
    seeded E f (jointEvent E a ε U f (event E m t l A κ)) =
      ((reference q m n p ⊗ₘ f.random).withDensity (fun w => E.likelihood t l A κ w.1))
        (favorable U f a ε) := by
  have := sampling_prob h
  subst q
  have hD := mevent h κ
  have hh := restricted_randomization_density f.random mobserve hD (h.measurable κ)
    (event_density h κ)
  simp only [Function.comp_def] at hh
  rw [← hh, Measure.map_apply (mobserve.prodMap measurable_id) (measurable_favorable hU _ _ _),
    Measure.restrict_apply ((mobserve.prodMap measurable_id) (measurable_favorable hU _ _ _))]
  rfl

end GraphClustering.Early
end
