module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic.Linarith

/-!
Appendix D, Lean Lemma 8. Work in the extended nonnegative reals throughout.
Cauchy–Schwarz on the product of counting measure and the reference law
allows a null event and infinite second moments, including simultaneously.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace GraphClustering
noncomputable section

/-- Any partition of the line by half-open intervals of a common length ε.
The left endpoints can be shifted arbitrarily, with either convention for ties. -/
structure IntervalPartition (ι : Type*) (ε : ℝ) where
  left : ι → ℝ
  interval : ι → Set ℝ
  shape : ∀ i, interval i = Ico (left i) (left i + ε) ∨
    interval i = Ioc (left i) (left i + ε)
  disjoint : Pairwise fun i j => Disjoint (interval i) (interval j)
  cover : ∀ x : ℝ, ∃ i, x ∈ interval i

variable {ι Θ Ω S : Type*} {ε : ℝ}
variable [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace S]

namespace IntervalPartition

/-- Concrete bins [a + iε, a + (i+1)ε). The origin a is arbitrary. -/
def shifted (a : ℝ) (he : 0 < ε) : IntervalPartition ℤ ε where
  left i := a + i * ε
  interval i := {x | ⌊(x - a) / ε⌋ = i}
  shape i := by
    left
    ext x
    simp only [mem_ofPred_eq, Int.floor_eq_iff, le_div_iff₀ he, div_lt_iff₀ he, mem_Ico]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  disjoint := by
    intro i j hij
    rw [disjoint_left]
    intro x hx hy
    exact hij ((show ⌊(x - a) / ε⌋ = i from hx).symm.trans hy)
  cover x := ⟨⌊(x - a) / ε⌋, rfl⟩

variable (B : IntervalPartition ι ε)

private theorem measurable_interval (i : ι) : MeasurableSet (B.interval i) := by
  rcases B.shape i with hi | hi
  · rw [hi]; exact measurableSet_Ico
  · rw [hi]; exact measurableSet_Ioc

private theorem interior_subset (i : ι) : Ioo (B.left i) (B.left i + ε) ⊆ B.interval i := by
  rcases B.shape i with hi | hi
  · rw [hi]; exact Ioo_subset_Ico_self
  · rw [hi]; exact Ioo_subset_Ioc_self

private theorem interval_subset (i : ι) : B.interval i ⊆ Icc (B.left i) (B.left i + ε) := by
  rcases B.shape i with hi | hi
  · rw [hi]; exact Ico_subset_Icc_self
  · rw [hi]; exact Ioc_subset_Icc_self

/-- Distinct intervals cannot have two left endpoints in the same slot of width ε. -/
private theorem slot_injective (he : 0 < ε) (a : ℝ) :
    Function.Injective (fun i => ⌊(B.left i - a) / ε⌋) := by
  intro i j h
  let k := ⌊(B.left j - a) / ε⌋
  have hi : (k : ℝ) * ε ≤ B.left i - a ∧ B.left i - a < ((k : ℝ) + 1) * ε := by
    apply And.intro
    · apply (le_div_iff₀ he).mp
      rw [show k = ⌊(B.left i - a) / ε⌋ from h.symm]
      exact Int.floor_le _
    · apply (div_lt_iff₀ he).mp
      rw [show k = ⌊(B.left i - a) / ε⌋ from h.symm]
      exact Int.lt_floor_add_one _
  have hj : (k : ℝ) * ε ≤ B.left j - a ∧ B.left j - a < ((k : ℝ) + 1) * ε :=
    ⟨(le_div_iff₀ he).mp (Int.floor_le _), (div_lt_iff₀ he).mp (Int.lt_floor_add_one _)⟩
  by_contra hne
  let z := (B.left i + B.left j + ε) / 2
  apply (disjoint_left.mp (B.disjoint hne)) (a := z)
  · apply B.interior_subset
    unfold z
    constructor <;> linarith
  · apply B.interior_subset
    unfold z
    constructor <;> linarith

/-- A successful interval has its left endpoint between x − 2ε and x + ε. -/
private def near (x : ℝ) : Set ι := {i | x - 2 * ε ≤ B.left i ∧ B.left i ≤ x + ε}

private theorem mem_near {x y : ℝ} {i : ι} (hy : y ∈ B.interval i) (h : |x - y| ≤ ε) :
    i ∈ B.near x := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  obtain ⟨h₃, h₄⟩ := B.interval_subset i hy
  constructor <;> linarith

private theorem four_slots (he : 0 < ε) (x : ℝ) :
    ∃ s : Finset ι, (∀ i, i ∈ s ↔ i ∈ B.near x) ∧ s.card ≤ 4 := by
  let a := x - 2 * ε
  let k := fun i => ⌊(B.left i - a) / ε⌋
  have hinj : Function.Injective k := B.slot_injective he a
  have hm : MapsTo k (B.near x) (Icc 0 3) := by
    intro i hi
    obtain ⟨h₁, h₂⟩ := hi
    constructor
    · exact Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr h₁) he.le)
    · have h : (B.left i - a) / ε ≤ 3 := (div_le_iff₀ he).mpr (by unfold a; linarith)
      have h' := (Int.floor_le _).trans h
      exact_mod_cast h'
  have hfin := Set.Finite.of_injOn hm hinj.injOn (Set.finite_Icc _ _)
  refine ⟨hfin.toFinset, fun _ => hfin.mem_toFinset, ?_⟩
  have hslot : MapsTo k (↑hfin.toFinset : Set ι) (↑(Finset.Icc (0 : ℤ) 3) : Set ℤ) := by
    simpa using hm
  exact (Finset.card_le_card_of_injOn k hslot hinj.injOn).trans (by decide)

/-- L_I is the restricted observation density integrated over parameters in bin I. -/
def likelihood (π : Measure Θ) (c : Θ → ℝ) (L : Θ × Ω → ℝ≥0∞) (i : ι) (o : Ω) : ℝ≥0∞ :=
  ∫⁻ θ in c ⁻¹' B.interval i, L (θ, o) ∂π

private def gate (A : Set Ω) (u : Ω → ℝ) (p : ι × Ω) : ℝ≥0∞ :=
  {o | o ∈ A ∧ p.1 ∈ B.near (u o)}.indicator (fun _ => 1) p.2

variable {π : Measure Θ} {Q : Measure Ω} {A : Set Ω} {u : Ω → ℝ}
    {c : Θ → ℝ} {L : Θ × Ω → ℝ≥0∞}

private theorem measurable_gate [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (hA : MeasurableSet A) (hu : Measurable u) : Measurable (B.gate A u) := by
  refine measurable_from_prod_countable_right fun i => ?_
  change Measurable ({o | o ∈ A ∧ i ∈ B.near (u o)}.indicator (fun _ => (1 : ℝ≥0∞)))
  apply Measurable.indicator measurable_const
  exact hA.inter ((measurableSet_le (hu.sub measurable_const) measurable_const).inter
    (measurableSet_le measurable_const (hu.add measurable_const)))

private theorem gate_bound [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    [IsProbabilityMeasure Q] (he : 0 < ε) (hA : MeasurableSet A) (hu : Measurable u) :
    (∫⁻ p, B.gate A u p ^ 2 ∂Measure.count.prod Q) ≤ 4 * Q A := by
  rw [lintegral_prod_symm' _ ((B.measurable_gate hA hu).pow_const (2 : ℕ)),
    ← setLIntegral_const A (4 : ℝ≥0∞), ← lintegral_indicator hA]
  apply lintegral_mono
  intro o
  dsimp only
  rw [lintegral_count]
  obtain ⟨s, hs, hcard⟩ := B.four_slots he (u o)
  rw [tsum_eq_sum (s := s)]
  · by_cases ho : o ∈ A
    · rw [indicator_of_mem ho]
      calc
        _ = ∑ _i ∈ s, (1 : ℝ≥0∞) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hmem := (hs i).mp hi
          simp [gate, ho, hmem]
        _ = (s.card : ℝ≥0∞) := by simp
        _ ≤ 4 := by exact_mod_cast hcard
    · simp [gate, ho]
  · intro i hi
    have hmem := mt (hs i).mpr hi
    simp [gate, hmem]

private theorem select_bins [Countable ι] (hc : Measurable c) (hL : Measurable L)
    (A : Set Ω) (u : Ω → ℝ) (o : Ω) (π : Measure Θ) :
    (∫⁻ θ, {t | o ∈ A ∧ |u o - c t| ≤ ε}.indicator (fun t => L (t, o)) θ ∂π)
    ≤ ∑' i, B.gate A u (i, o) * B.likelihood π c L i o := by
  let f (i : ι) := (c ⁻¹' B.interval i).indicator (fun t => L (t, o))
  have hf (i : ι) : Measurable (f i) :=
    (hL.comp (measurable_id.prodMk measurable_const)).indicator (hc (B.measurable_interval i))
  let g (i : ι) (t : Θ) := B.gate A u (i, o) * f i t
  calc
    _ ≤ ∫⁻ θ, ∑' i, g i θ ∂π := by
      apply lintegral_mono
      apply indicator_le
      intro θ hθ
      obtain ⟨ho, hx⟩ := hθ
      obtain ⟨i, hi⟩ := B.cover (c θ)
      refine le_trans ?_ (le_tsum (fun j => g j θ) i)
      have hnear := B.mem_near hi hx
      simp [g, f, gate, ho, hnear, hi]
    _ = ∑' i, ∫⁻ θ, g i θ ∂π :=
      lintegral_tsum fun i => (measurable_const.mul (hf i)).aemeasurable
    _ = _ := by
      congr 1
      funext i
      unfold g
      rw [lintegral_const_mul _ (hf i)]
      unfold f likelihood
      rw [lintegral_indicator (hc (B.measurable_interval i))]

private theorem density_bound [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (he : 0 < ε) (hc : Measurable c) (hL : Measurable L)
    (hA : MeasurableSet A) (hu : Measurable u) :
    (∫⁻ o, ∫⁻ θ, {t | o ∈ A ∧ |u o - c t| ≤ ε}.indicator (fun t => L (t, o)) θ ∂π ∂Q)
    ≤ (4 * Q A * ∑' i, ∫⁻ o, B.likelihood π c L i o ^ 2 ∂Q) ^ (1 / (2 : ℝ)) := by
  let : Countable ι := (B.slot_injective he 0).countable
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let μ : Measure (ι × Ω) := Measure.count.prod Q
  let g := B.gate A u
  let f (p : ι × Ω) := B.likelihood π c L p.1 p.2
  have hg : Measurable g := B.measurable_gate hA hu
  have hf : Measurable f := by
    refine measurable_from_prod_countable_right fun i => ?_
    exact Measurable.lintegral_prod_left' (μ := π.restrict (c ⁻¹' B.interval i)) hL
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hg.aemeasurable hf.aemeasurable
  simp only [ENNReal.rpow_two] at hCS
  have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine le_trans ?_ (hCS.trans ?_)
  · unfold μ
    rw [lintegral_prod_symm' _ (hg.mul hf)]
    apply lintegral_mono
    intro o
    dsimp only
    rw [lintegral_count]
    exact B.select_bins hc hL A u o π
  · rw [ENNReal.mul_rpow_of_nonneg _ _ hpos]
    refine mul_le_mul (ENNReal.rpow_le_rpow (B.gate_bound (Q := Q) he hA hu) hpos)
      ?_ (by exact bot_le) (by exact bot_le)
    apply le_of_eq
    unfold μ
    rw [lintegral_prod _ (hf.pow_const (2 : ℕ)).aemeasurable, lintegral_count]

end IntervalPartition

/-- Lemma 8, equation (13). The sample space S can include latent variables.
Restrict the joint law to D θ before taking its observation marginal. The
density condition is exactly equality of that marginal with L θ times Q.
The observation can contain the estimator's random draws. -/
theorem restricted_interval_bound {π : Measure Θ} {Q : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (B : IntervalPartition ι ε) (he : 0 < ε)
    (P : Θ → Measure S) (D : Θ → Set S)
    {obs : Θ → S → Ω} (hobs : ∀ θ, Measurable (obs θ))
    {L : Θ × Ω → ℝ≥0∞} (hL : Measurable L)
    (hden : ∀ θ, ((P θ).restrict (D θ)).map (obs θ) = Q.withDensity (fun o => L (θ, o)))
    {c : Θ → ℝ} (hc : Measurable c) {u : Ω → ℝ} (hu : Measurable u)
    {A : Set Ω} (hA : MeasurableSet A) :
    (∫⁻ θ, P θ ((obs θ ⁻¹' {o | o ∈ A ∧ |u o - c θ| ≤ ε}) ∩ D θ) ∂π)
    ≤ (4 * Q A * ∑' i, ∫⁻ o, B.likelihood π c L i o ^ 2 ∂Q) ^ (1 / (2 : ℝ)) := by
  let E := {p : Θ × Ω | p.2 ∈ A ∧ |u p.2 - c p.1| ≤ ε}
  have hE : MeasurableSet E := (measurable_snd hA).inter
    (measurableSet_le (continuous_abs.measurable.comp
      ((hu.comp measurable_snd).sub (hc.comp measurable_fst))) measurable_const)
  have hswap : (∫⁻ θ, ∫⁻ o, E.indicator L (θ, o) ∂Q ∂π) =
      ∫⁻ o, ∫⁻ θ, E.indicator L (θ, o) ∂π ∂Q :=
    lintegral_lintegral_swap (hL.indicator hE).aemeasurable
  refine le_trans (le_of_eq ?_) (hswap.le.trans ?_)
  · apply lintegral_congr
    intro θ
    let T := {o | o ∈ A ∧ |u o - c θ| ≤ ε}
    have hT : MeasurableSet T := hA.inter (measurableSet_le
      (continuous_abs.measurable.comp (hu.sub measurable_const)) measurable_const)
    change P θ ((obs θ ⁻¹' T) ∩ D θ) = _
    rw [← Measure.restrict_apply (hobs θ hT), ← Measure.map_apply (hobs θ) hT,
      hden θ, withDensity_apply _ hT, ← lintegral_indicator hT]
    apply lintegral_congr
    intro o
    simp [E, T, indicator]
  · refine le_trans (le_of_eq ?_) (B.density_bound (π := π) (Q := Q) he hc hL hA hu)
    apply lintegral_congr
    intro o
    apply lintegral_congr
    intro θ
    simp [E, indicator]

end
end GraphClustering
