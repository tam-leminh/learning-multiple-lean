module

public import PathFluctuationBlocks
public import PathMatrixControl
public import Mathlib.Analysis.MeanInequalities

/-! Appendix N, Step 4. A measurable envelope gives a single exception
for all bounded linear combinations of the deterministic basis terms.
All deletion assumptions are on an individual term and one deleted block. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Finset MeasureTheory Filter

namespace GraphClustering.Path

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {ν : Measure Ω} {G : ι → Ω → ℝ} {B : ℝ} {n b : ℕ}

def basisEnvelope (ν : Measure Ω) (G : ι → Ω → ℝ) (B : ℝ) (x : Ω) : ℝ :=
  B * ∑ r, |G r x - ∫ y, G r y ∂ν|

theorem basisEnvelope_nonneg (hB : 0 ≤ B) (x : Ω) : 0 ≤ basisEnvelope ν G B x :=
  mul_nonneg hB (sum_nonneg fun _ _ => abs_nonneg _)

theorem basisEnvelope_measurable (hG : ∀ r, Measurable (G r)) (ν : Measure Ω) (B : ℝ) :
    Measurable (basisEnvelope ν G B) := by
  unfold basisEnvelope
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun r _ =>
    continuous_abs.measurable.comp ((hG r).sub measurable_const))

/-- Deterministic coefficients can be chosen arbitrarily after the good
event is fixed. The expectation in the bound is the mean at fixed coefficients. -/
theorem basisEnvelope_dominates (hi : ∀ r, Integrable (G r) ν) (x : Ω)
    (c : ι → ℝ) (hc : ∀ r, |c r| ≤ B) :
    |(∑ r, c r * G r x) - ∫ y, ∑ r, c r * G r y ∂ν| ≤ basisEnvelope ν G B x := by
  rw [integral_finsetSum _ (fun r _ => (hi r).const_mul (c r))]
  simp only [integral_const_mul, ← sum_sub_distrib, ← mul_sub, basisEnvelope, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun r _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)

private theorem envelope_discrete (hp : 0 < b) (F : ι → ℝ) (hF : ∀ r, 0 ≤ F r) :
    (∑ r, F r)^b ≤ (Fintype.card ι:ℝ)^(b-1) * ∑ r, F r ^ b := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := F) univ
    (show (1:ℝ) ≤ b by exact_mod_cast hp) (fun i _ => hF i)
  rw [← show ((b-1:ℕ):ℝ) = b-1 by rw [Nat.cast_sub hp, Nat.cast_one]] at h
  simpa only [Real.rpow_natCast, card_univ] using h

private theorem envelope_moment {U : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (hG : ∀ r, Measurable (G r))
    (hint : ∀ r, Integrable (fun x => |G r x - ∫ y, G r y ∂ν| ^ b) ν)
    (hm : ∀ r, (∫ x, |G r x - ∫ y, G r y ∂ν| ^ b ∂ν) ≤ U) :
    Integrable (fun x => basisEnvelope ν G B x ^ b) ν ∧
    (∫ x, basisEnvelope ν G B x ^ b ∂ν) ≤ (B * Fintype.card ι)^b * U := by
  let F := fun (r : ι) x => |G r x - ∫ y, G r y ∂ν| ^ b
  let C := B ^ b * (Fintype.card ι:ℝ)^(b-1)
  have hc : 0 ≤ C := by unfold C; positivity
  have hi : Integrable (fun x => C * ∑ r, F r x) ν :=
    (integrable_finsetSum _ (fun r _ => hint r)).const_mul C
  have hle (x : Ω) : basisEnvelope ν G B x ^ b ≤ C * ∑ r, F r x := by
    rw [basisEnvelope, mul_pow]
    unfold C F
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (envelope_discrete hb _ (fun _ => abs_nonneg _))
      (pow_nonneg hB _)
  have hs : Integrable (fun x => basisEnvelope ν G B x ^ b) ν := by
    refine hi.mono' ((basisEnvelope_measurable hG ν B).pow_const b).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (basisEnvelope_nonneg hB x) b)]
    exact hle x
  refine ⟨hs,(integral_mono hs hi hle).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun r _ => hint r)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun r _ => hm r) hc).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_pow]
  unfold C
  rw [mul_assoc (B ^ b), ← pow_succ, Nat.sub_add_cancel hb]

variable {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
  {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
  {H : ι → (∀ i, E i) → ℝ} {A : ℝ}

/-- The hypotheses of (44) needed for each deterministic basis element.
A separate deletion function can be provided for each basis index. -/
structure BasisDeletion (μ : ∀ i, Measure (E i)) (H : ι → (∀ i, E i) → ℝ)
    (b : ℕ) (A : ℝ) : Prop where
  measurable : ∀ r, Measurable (H r)
  deletion : ∀ r, ∃ D : Fin n → (∀ i, E i) → ℝ,
    (∀ i, Measurable (D i)) ∧
    (∀ i x y, (∀ j, j ≠ i → x j = y j) → D i x = D i y) ∧
    (∀ i, Integrable (fun x => |H r x - D i x| ^ (2*b)) (Measure.pi μ)) ∧
    (∀ i, (∫ x, |H r x - D i x| ^ (2*b) ∂(Measure.pi μ)) ≤ (A / n) ^ (2*b))

def momentFactor (b : ℕ) : ℝ := (2 * (2:ℝ)^(2*b))^b * 2^(2*b)

omit [Fintype ι] in
theorem BasisDeletion.centered (h : BasisDeletion μ H b A) (hb : 0 < b) (hn : 0 < n)
    (r : ι) :
    Integrable (fun x => |H r x - ∫ y, H r y ∂(Measure.pi μ)| ^ (2*b)) (Measure.pi μ) ∧
    (∫ x, |H r x - ∫ y, H r y ∂(Measure.pi μ)| ^ (2*b) ∂(Measure.pi μ)) ≤
      momentFactor b * (n:ℝ)^b * (A / n)^(2*b) := by
  obtain ⟨D, hD, hf, hi, hu⟩ := h.deletion r
  exact independent_deletion_bound hb hn (h.measurable r) hD hf hi hu

omit [Fintype ι] in
theorem BasisDeletion.integrable (h : BasisDeletion μ H b A) (hb : 0 < b) (hn : 0 < n)
    (r : ι) : Integrable (H r) (Measure.pi μ) := by
  let m := ∫ y, H r y ∂(Measure.pi μ)
  have hi := (h.centered hb hn r).1
  refine ((integrable_const (1 + |m|)).add hi).mono' (h.measurable r).aestronglyMeasurable ?_
  filter_upwards with x
  change ‖H r x‖ ≤ 1 + |m| + |H r x - m|^(2*b)
  rw [Real.norm_eq_abs]
  have ht : |H r x| ≤ |H r x - m| + |m| := by
    simpa using abs_add_le (H r x - m) m
  rcases le_total |H r x - m| 1 with hh | hh
  · linarith only [ht, hh, pow_nonneg (abs_nonneg (H r x - m)) (2*b)]
  · have hpow := pow_le_pow_right₀ hh (show 1 ≤ 2*b by omega)
    rw [pow_one] at hpow
    linarith only [ht, hpow]

/-- The 2b-th moment bound gains exactly one power of the basis size
per factor. There is no extra union-bound factor. -/
theorem uniform_deletion_bound (h : BasisDeletion μ H b A)
    (hb : 0 < b) (hn : 0 < n) (hB : 0 ≤ B) :
    Integrable (fun x => basisEnvelope (Measure.pi μ) H B x ^ (2*b)) (Measure.pi μ) ∧
    (∫ x, basisEnvelope (Measure.pi μ) H B x ^ (2*b) ∂(Measure.pi μ)) ≤
      momentFactor b * (A * B * Fintype.card ι)^(2*b) / (n:ℝ)^b := by
  obtain ⟨hi, hbound⟩ := envelope_moment (by omega : 0 < 2*b) hB h.measurable
    (fun r => (h.centered hb hn r).1) (fun r => (h.centered hb hn r).2)
  refine ⟨hi,hbound.trans_eq ?_⟩
  rw [div_pow, show (n:ℝ)^(2*b) = ((n:ℝ)^b)^2 by rw [mul_comm, pow_mul]]
  simp only [mul_pow]
  field_simp

theorem uniform_deletion_tail (h : BasisDeletion μ H b A)
    (hb : 0 < b) (hn : 0 < n) (hB : 0 ≤ B) :
    (Measure.pi μ).real {x | scale n ≤ basisEnvelope (Measure.pi μ) H B x} ≤
      momentFactor b * (A * B * Fintype.card ι)^(2*b) * (n:ℝ)^(-(b:ℝ)/3) := by
  obtain ⟨hi, hm⟩ := uniform_deletion_bound h hb hn hB
  have ht : 0 < scale n := by unfold scale; positivity
  have hx := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hpow : (scale n)^(2*b) * (n:ℝ)^(-(b:ℝ)/3) = ((n:ℝ)^b)⁻¹ := by
    rw [scale, ← Real.rpow_natCast _ (2*b), ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
      show -(1 / 3 : ℝ) * ↑(2*b:ℕ) + -(b:ℝ)/3 = -(b:ℝ) by push_cast; ring,
      Real.rpow_neg hx.le, Real.rpow_natCast]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => pow_nonneg (basisEnvelope_nonneg hB x) _) hi ((scale n)^(2*b))
  apply (mul_le_mul_iff_right₀ (show 0 < (scale n)^(2*b) by positivity)).mp
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
    (fun x hx => pow_le_pow_left₀ ht.le hx (2*b))) (by positivity)) (hmarkov.trans (hm.trans_eq ?_))
  rw [div_eq_mul_inv, ← hpow]
  ring

end GraphClustering.Path
end
