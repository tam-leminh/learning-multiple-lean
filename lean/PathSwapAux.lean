module

public import PathSwapPosterior
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Appendix N, (39)–(40). Concentration of both auxiliary propensity
sums under the original law, including their dependence on the graph. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Path
open Degree Finset Filter Real
open scoped Topology

variable {ℓ n : ℕ} {δ R τ t : ℝ} {η : Param ℓ}

private theorem bad_split {a b c d e : ℝ} (he : |c - d| ≤ e) (t : ℝ) :
    (if 2 * t + e < |a - d| then (1 : ℝ) else 0) ≤
      (if t < |a - b| then 1 else 0) + (if t < |b - c| then 1 else 0) := by
  have hu := abs_sub_le a b d
  have hv := abs_sub_le b c d
  split_ifs <;> linarith

variable [NeZero ℓ]

theorem auxiliary_tail (hδ : 0 < δ) (hη : InBox δ R η) (hτ : |τ| ≤ 1)
    (hn : 0 < n) (hR : R ≤ (n : ℝ)) (hN : 1 + 2 * R ^ 2 / δ ≤ n)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (s : Bool) :
    Expect (jointMass (n := n) η τ) (fun x _ h =>
      if 2 * t + |∑' k, biasConst R k| / n < |auxiliaryRate η R s x h - rateTarget η R s|
      then 1 else 0) ≤ 2 * exp (-(n * t ^ 2) / 16) +
      4 * exp (-(n * t ^ 2) / (1024 * (1 + 2 * R ^ 2 / δ) ^ 2)) := by
  let H := degreeAverage (ℓ := ℓ) (n := n) s (posteriorRate η R)
  let F : JointTest ℓ n := fun x g h =>
    if t < |auxiliaryRate η R s x h - H x g| then 1 else 0
  let G (x : Fin n → Label ℓ) (g : Graph n) : ℝ :=
    if t < |H x g - jointAvg η τ H| then 1 else 0
  have hnr : 2 * R ^ 2 / δ ≤ n := by linarith
  have hc : Expect (jointMass η τ) F ≤ 2 * exp (-(n * t ^ 2) / 16) :=
    Expect_conditional_le hδ hη hτ hnr (auxiliary_conditional_tail hδ hη hn ht ht1 s)
  have hd := degreeAverage_tail hδ hη hτ hN ht ht1 s (posteriorRate_bound hδ hη)
  refine le_trans (b := Expect (jointMass η τ) (fun x g h => F x g h + G x g)) ?_ ?_
  · refine Expect_mono (jointMass_nonneg hδ hη hτ hnr) ?_
    intro x g h
    exact bad_split (a := auxiliaryRate η R s x h) (b := H x g)
      (posteriorRate_bias hδ hη τ hn hR s) t
  · rw [Expect_add _ F (fun x g _ => G x g), Expect_joint hδ hη τ G]
    exact add_le_add hc hd

omit [NeZero ℓ] in
private theorem centered_aux (hD : 0 < mean η) (hR : 0 < R) (hn : 0 < (n : ℝ))
    (x : Fin n → Label ℓ) (h : Fin n → Fin ℓ) (s : Bool) :
    (if s then signedSum η (swapLabels x h) else propensitySum η (swapLabels x h) - n) =
      (auxiliaryRate η R s x h - rateTarget η R s) * n * (R / mean η) := by
  cases s
  · simp only [propensitySum, auxiliaryRate, rateTarget, swapLabels,
      Bool.false_eq_true, ite_false, one_mul, ← sum_div]
    field_simp
  · simp only [signedSum, auxiliaryRate, rateTarget, swapLabels, ite_true,
      sub_zero, ← mul_div_assoc, ← sum_div]
    field_simp
    rfl

omit [NeZero ℓ] in
private theorem aux_control {A B : ℝ} (hδ : 0 < δ) (hη : InBox δ R η) (hR : 0 < R)
    (hn : 1 ≤ (n : ℝ)) (hc : A ^ 2 * (R / δ) ^ 2 ≤ B)
    (x : Fin n → Label ℓ) (h : Fin n → Fin ℓ)
    (ht : ∀ s, |auxiliaryRate η R s x h - rateTarget η R s| ≤ A * sqrt (log n / n)) :
    SquareControl η (swapLabels x h) B := by
  have hn0 := zero_lt_one.trans_le hn
  have hm : δ ≤ mean η := by
    calc
      δ = ∑ i, η.1 i * δ := by rw [← sum_mul, hη.total, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate i) (hδ.le.trans (hη.weight i))
  have hD := hδ.trans_le hm
  have hlog := log_nonneg hn
  have hu (s : Bool) :
      (if s then signedSum η (swapLabels x h) else propensitySum η (swapLabels x h) - n) ^ 2 ≤
        B * n * log n := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (ht s) 2
    rw [sq_abs, mul_pow, sq_sqrt (div_nonneg hlog hn0.le)] at hsq
    rw [centered_aux hD hR hn0, mul_pow, mul_pow]
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
      (pow_le_pow_left₀ (div_nonneg hR.le hD.le)
        (div_le_div_of_nonneg_left hR.le hδ hm) 2)
      (sq_nonneg _) (by positivity)).trans ?_
    calc
      _ = (A ^ 2 * (R / δ) ^ 2) * n * log n := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hn0.le) hlog
  exact ⟨hu false, hu true⟩

private theorem shrink_scale (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D * sqrt (log n / n) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ht.sqrt.const_mul D
  rw [sqrt_zero, mul_zero] at h
  exact h.eventually (ge_mem_nhds zero_lt_one)

private theorem inverse_le_scale {z : ℝ} (hz : 1 ≤ z) (hl : 1 ≤ log z) :
    1 / z ≤ sqrt (log z / z) := by
  have hp := zero_lt_one.trans_le hz
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, one_pow, sq, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one hp).mpr hz |>.trans hl) hp.le

private theorem scaled_tail {z M H : ℝ} (hz : 0 < z) (hl : 0 ≤ log z)
    (hM : 0 < M) (hH : 0 < H) :
    exp (-(z * (sqrt (H*M) * sqrt (log z / z))^2) / H) = z^(-M) := by
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), rpow_def_of_pos hz]
  congr 1
  field_simp

/-- Simultaneous signed and unsigned auxiliary propensity control under P.
The coefficient is uniform in the admissible law and chosen before n. -/
theorem auxiliary_control (hδ : 0 < δ) (hR : δ ≤ R) :
    ∀ M : ℝ, 0 < M → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η → |τ| ≤ 1 →
        Expect (jointMass (n := n) η τ)
          (fun x _ h => if SquareControl η (swapLabels x h) B then 0 else 1) ≤
          12 * (n : ℝ) ^ (-M) := by
  intro M hM
  let H := 1024 * (1 + 2 * R ^ 2 / δ) ^ 2
  let D := sqrt (H * M)
  let b := |∑' k, biasConst R k|
  let A := 2 * D + b
  let B := A ^ 2 * (R / δ) ^ 2
  have hR0 := hδ.trans_le hR
  have hH : 0 < H := by unfold H; positivity
  have hD : 0 < D := by unfold D; positivity
  have hb : 0 ≤ b := abs_nonneg _
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  have hnlim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hnlim.eventually (eventually_ge_atTop R),
      hnlim.eventually (eventually_ge_atTop (1 + 2 * R ^ 2 / δ)),
      (Real.tendsto_log_atTop.comp hnlim).eventually (eventually_ge_atTop 1),
      shrink_scale D] with n hn hnR hN hl hsmall
  intro η τ hη hτ
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl' : 1 ≤ log n := hl
  have hn' : 1 + 2 * R ^ 2 / δ ≤ n := hN
  let u := sqrt (log n / n)
  let t := D * u
  have ht : 0 ≤ t := mul_nonneg hD.le (sqrt_nonneg _)
  have hdom : 2 * t + b / n ≤ A * u := by
    rw [show b / (n : ℝ) = b * (1 / n) by ring]
    unfold A t
    rw [add_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (inverse_le_scale hn1 hl') hb)
  let F (s : Bool) : JointTest ℓ n := fun x _ h =>
    if 2 * t + b / n < |auxiliaryRate η R s x h - rateTarget η R s| then 1 else 0
  have htail (s : Bool) : Expect (jointMass η τ) (F s) ≤ 6 * (n : ℝ) ^ (-M) := by
    have hscale : exp (-(n * t ^ 2) / H) = (n : ℝ) ^ (-M) :=
      scaled_tail hn0 (zero_le_one.trans hl') hM hH
    have h16 : (16 : ℝ) ≤ H := by
      have hp : 0 ≤ 2 * R ^ 2 / δ := by positivity
      unfold H
      nlinarith only [hp, sq_nonneg (2 * R ^ 2 / δ)]
    have hscale' : exp (-(n * t ^ 2) / 16) ≤ (n : ℝ) ^ (-M) := by
      rw [← hscale, exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h16
    refine (auxiliary_tail hδ hη hτ hn hnR hn' ht hsmall s).trans ?_
    change 2 * exp (-(n * t ^ 2) / 16) + 4 * exp (-(n * t ^ 2) / H) ≤ _
    rw [hscale]
    linarith only [hscale']
  have hp : 2 * R ^ 2 / δ ≤ n := by linarith only [hn']
  refine le_trans (b := Expect (jointMass η τ) (fun x g h =>
      F false x g h + F true x g h)) ?_ ?_
  · refine Expect_mono (jointMass_nonneg hδ hη hτ hp) ?_
    intro x g h
    have hsq (hh : ∀ s, |auxiliaryRate η R s x h - rateTarget η R s| ≤ 2 * t + b / n) :
        SquareControl η (swapLabels x h) B :=
      aux_control (A := A) hδ hη hR0 hn1 le_rfl x h (fun s => (hh s).trans hdom)
    unfold F
    split_ifs with hg h₀ h₁ <;> norm_num
    apply False.elim
    apply hg
    apply hsq
    intro s
    cases s <;> exact le_of_not_gt (by assumption)
  · rw [Expect_add _ (F false) (F true)]
    linarith only [htail false, htail true]

end GraphClustering.Path
end
