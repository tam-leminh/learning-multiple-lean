module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
Appendix D, Lean Lemma 8. We work with the observation density after restriction
and marginalization of the latent variables. Its integral need not be one.
The target is bounded in both models. Observations and prior draws can have
arbitrary probability laws. The bin with index i is [i ε, (i+1) ε).
-/

@[expose] public section

open MeasureTheory Set Filter
namespace GraphClustering
noncomputable section

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

def cell (c : Θ → ℝ) (ε : ℝ) (i : ℤ) : Set Θ := {θ | ⌊c θ / ε⌋ = i}

private theorem measurable_cell {c : Θ → ℝ} (hc : Measurable c) (ε : ℝ) (i : ℤ) :
    MeasurableSet (cell c ε i) := by
  change MeasurableSet ((fun θ => c θ / ε) ⁻¹' ((Int.floor : ℝ → ℤ) ⁻¹' {i}))
  rw [Int.preimage_floor_singleton]
  exact (hc.div_const ε) measurableSet_Ico

/-- A bounded target needs only these finitely many bins. -/
def bins (B ε : ℝ) : Finset ℤ := Finset.Icc ⌊-B / ε⌋ ⌊B / ε⌋

private def window (x ε : ℝ) : Finset ℤ :=
  {⌊x / ε⌋ - 1, ⌊x / ε⌋, ⌊x / ε⌋ + 1}

private theorem near_mem {x y ε : ℝ} (he : 0 < ε) (h : |x - y| ≤ ε) :
    ⌊y / ε⌋ ∈ window x ε := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hl : x / ε - 1 ≤ y / ε := by
    rw [← div_self he.ne', ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  have hu : y / ε ≤ x / ε + 1 := by
    rw [← div_self he.ne', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  have lo := Int.floor_mono hl
  have hi := Int.floor_mono hu
  rw [Int.floor_sub_one] at lo
  rw [Int.floor_add_one] at hi
  simp only [window, Finset.mem_insert, Finset.mem_singleton]
  omega

def binDensity (π : Measure Θ) (c : Θ → ℝ) (ε : ℝ) (L : Θ × Ω → ℝ)
    (i : ℤ) (o : Ω) : ℝ := ∫ θ in cell c ε i, L (θ, o) ∂π

def energy (π : Measure Θ) (Q : Measure Ω) (c : Θ → ℝ) (B ε : ℝ)
    (L : Θ × Ω → ℝ) : ℝ :=
  ∑ i ∈ bins B ε, ∫ o, (binDensity π c ε L i o) ^ 2 ∂Q

/-- At one observation, success can receive mass from at most three bins. -/
private theorem pointwise_bound (π : Measure Θ) {c : Θ → ℝ} (hc : Measurable c)
    {B ε : ℝ} (hb : ∀ θ, |c θ| ≤ B) (he : 0 < ε) (x : ℝ)
    {l : Θ → ℝ} (hl : Integrable l π) (hn : ∀ θ, 0 ≤ l θ) :
    (∫ θ, {t | |x - c t| ≤ ε}.indicator l θ ∂π) ^ 2 ≤
      3 * ∑ i ∈ bins B ε, (∫ θ in cell c ε i, l θ ∂π) ^ 2 := by
  classical
  let s := window x ε ∩ bins B ε
  let a : ℤ → Θ → ℝ := fun i => (cell c ε i).indicator l
  have ha (i : ℤ) (_ : i ∈ s) : Integrable (a i) π := hl.indicator (measurable_cell hc ε i)
  have hp (i : ℤ) (θ : Θ) : 0 ≤ a i θ := indicator_nonneg (fun t _ => hn t) θ
  have hsel : MeasurableSet {t | |x - c t| ≤ ε} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub hc)) measurable_const
  have hsum : (∫ θ, {t | |x - c t| ≤ ε}.indicator l θ ∂π) ≤
      ∑ i ∈ s, ∫ θ in cell c ε i, l θ ∂π := by
    calc
      _ ≤ ∫ θ, ∑ i ∈ s, a i θ ∂π := by
        apply integral_mono (hl.indicator hsel) (integrable_finsetSum s ha)
        intro θ
        by_cases h : θ ∈ {t | |x - c t| ≤ ε}
        · have hmem : ⌊c θ / ε⌋ ∈ s := by
            obtain ⟨hlo, hhi⟩ := abs_le.mp (hb θ)
            exact Finset.mem_inter.mpr ⟨near_mem he h, Finset.mem_Icc.mpr
              ⟨Int.floor_mono (div_le_div_of_nonneg_right hlo he.le),
               Int.floor_mono (div_le_div_of_nonneg_right hhi he.le)⟩⟩
          rw [indicator_of_mem h]
          have eq : a ⌊c θ / ε⌋ θ = l θ := indicator_of_mem (show θ ∈ cell c ε _ from rfl) l
          exact eq.symm.le.trans (Finset.single_le_sum (fun i _ => hp i θ) hmem)
        · rw [indicator_of_notMem h]
          exact Finset.sum_nonneg fun i _ => hp i θ
      _ = _ := by
        rw [integral_finsetSum s ha]
        exact Finset.sum_congr rfl fun i _ => integral_indicator (measurable_cell hc ε i)
  have hcard : (s.card : ℝ) ≤ 3 := by
    have h : s.card ≤ (window x ε).card := Finset.card_le_card Finset.inter_subset_left
    have hw : (window x ε).card ≤ 3 := by
      unfold window
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast h.trans hw
  let v (i : ℤ) := ∫ θ in cell c ε i, l θ ∂π
  calc
    _ ≤ (∑ i ∈ s, v i) ^ 2 := pow_le_pow_left₀
      (integral_nonneg (indicator_nonneg (fun t _ => hn t))) hsum _
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, v i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) v
    _ ≤ _ := mul_le_mul hcard
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun i _ _ => sq_nonneg (v i)))
      (Finset.sum_nonneg fun i _ => sq_nonneg (v i)) (by norm_num)

private theorem integral_square_bound {Q : Measure Ω} [IsFiniteMeasure Q]
    {f H : Ω → ℝ} (hf : Integrable f Q) (hH : Integrable H Q)
    (h : ∀ᵐ o ∂Q, f o ^ 2 ≤ H o) (A : Set Ω) :
    (∫ o in A, f o ∂Q) ^ 2 ≤ Q.real A * ∫ o, H o ∂Q := by
  rcases measureReal_nonneg (μ := Q) (s := A) |>.eq_or_lt with hz | hpos
  · have hzero : Q A = 0 := (measureReal_eq_zero_iff (by finiteness)).mp hz.symm
    rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, ← hz]
    simp
  let r := (∫ o in A, f o ∂Q) / Q.real A
  have hlin : (2 * r) * (∫ o in A, f o ∂Q) ≤
      Q.real A * r ^ 2 + ∫ o, H o ∂Q := by
    have hmono : (∫ o in A, H o ∂Q) ≤ ∫ o, H o ∂Q :=
      integral_mono_measure Measure.restrict_le_self
        (h.mono fun o ho => (sq_nonneg _).trans ho) hH
    calc
      _ = ∫ o in A, (2 * r) * f o ∂Q := (integral_const_mul _ _).symm
      _ ≤ ∫ o in A, r ^ 2 + H o ∂Q := by
        apply integral_mono_ae (hf.integrableOn.const_mul _)
          ((integrable_const _).add hH.integrableOn)
        filter_upwards [ae_restrict_of_ae h] with o ho
        change 2 * r * f o ≤ r ^ 2 + H o
        nlinarith [sq_nonneg (r - f o)]
      _ ≤ _ := by
        rw [integral_add (integrable_const _) hH.integrableOn, setIntegral_const, smul_eq_mul]
        exact add_le_add_right hmono _
  unfold r at hlin
  field_simp at hlin
  nlinarith only [hlin]

def success (π : Measure Θ) (Q : Measure Ω) (c : Θ → ℝ) (ε : ℝ)
    (L : Θ × Ω → ℝ) (u : Ω → ℝ) (A : Set Ω) : ℝ :=
  ∫ z, {p : Θ × Ω | p.2 ∈ A ∧ |u p.2 - c p.1| ≤ ε}.indicator L z ∂π.prod Q

/-- Equation (13) with 3 in place of 4 for the half-open partition.
The observation event A remains arbitrary, as required for Theorem 4. -/
theorem interval_bound {π : Measure Θ} {Q : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    {c : Θ → ℝ} (hc : Measurable c) {B ε : ℝ}
    (hb : ∀ θ, |c θ| ≤ B) (he : 0 < ε)
    {L : Θ × Ω → ℝ} (hl : Integrable L (π.prod Q)) (hn : ∀ z, 0 ≤ L z)
    (h₂ : ∀ i ∈ bins B ε, Integrable (fun o => binDensity π c ε L i o ^ 2) Q)
    {u : Ω → ℝ} (hu : Measurable u) {A : Set Ω} (hA : MeasurableSet A) :
    success π Q c ε L u A ≤ Real.sqrt (3 * Q.real A * energy π Q c B ε L) := by
  let E := {z : Θ × Ω | |u z.2 - c z.1| ≤ ε}
  have hE : MeasurableSet E := measurableSet_le (continuous_abs.measurable.comp
    ((hu.comp measurable_snd).sub (hc.comp measurable_fst))) measurable_const
  let f (o : Ω) := ∫ θ, E.indicator L (θ, o) ∂π
  let H (o : Ω) := 3 * ∑ i ∈ bins B ε, binDensity π c ε L i o ^ 2
  have hf : Integrable f Q := (hl.indicator hE).integral_prod_right
  have hH : Integrable H Q := (integrable_finsetSum _ h₂).const_mul _
  have hpt : ∀ᵐ o ∂Q, f o ^ 2 ≤ H o := by
    filter_upwards [hl.prod_left_ae] with o ho
    have hfun : (fun θ => E.indicator L (θ, o)) =
        {θ | |u o - c θ| ≤ ε}.indicator (fun θ => L (θ, o)) := by
      ext θ
      simp only [E, indicator, mem_ofPred_eq]
    unfold f
    rw [hfun]
    exact pointwise_bound π hc hb he (u o) ho fun θ => hn (θ, o)
  have heq : success π Q c ε L u A = ∫ o in A, f o ∂Q := by
    let F := {z : Θ × Ω | z.2 ∈ A ∧ |u z.2 - c z.1| ≤ ε}
    have hF : MeasurableSet F := (measurable_snd hA).inter hE
    unfold success
    rw [integral_prod_symm _ (hl.indicator hF), ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards with o
    by_cases ho : o ∈ A
    · simp [F, E, f, indicator, ho]
    · simp [F, indicator, ho]
  rw [heq]
  apply Real.le_sqrt_of_sq_le
  apply (integral_square_bound hf hH hpt A).trans
  unfold H energy
  rw [integral_const_mul, integral_finsetSum _ h₂]
  exact le_of_eq (by ring)

end
end GraphClustering
