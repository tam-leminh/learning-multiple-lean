module

public import DegreeBias
public import DegreeExpectation
public import DegreeLaw
public import DegreeTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Appendix N, Lean Lemma 17(i), Steps 2 and 3. Convert the concentration of a
single degree frequency about its finite-sample mean into a bound on all
the first 2ℓ empirical frequencies about their limiting mixture masses.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace GraphClustering.Degree

variable {ℓ n : ℕ} {δ R : ℝ}

private def totalBias (ℓ : ℕ) (R : ℝ) : ℝ :=
  ∑ k : Fin (2*ℓ), biasConst R k.val

private theorem nonneg_bias (hR : 0 ≤ R) (k : ℕ) : 0 ≤ biasConst R k := by
  unfold biasConst
  positivity

private theorem mean_bias {η : Param ℓ} (hδ : 0 < δ) (hη : InBox δ R η)
    (τ : ℝ) (hn : 0 < n) (hℓ : 2*ℓ ≤ n) (hr : 0 ≤ R) (hR : R ≤ n) (k : Fin (2*ℓ)) :
    |graphAvg (n:=n) η τ (freq k.val) - first η k| ≤ totalBias ℓ R / n := by
  have hm : biasConst R k.val ≤ totalBias ℓ R :=
    Finset.single_le_sum (f := fun i : Fin (2*ℓ) => biasConst R i.val)
      (fun _ _ => nonneg_bias hr _) (Finset.mem_univ k)
  rw [graph_freq_mean hδ hη τ hn, first, mass, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, η.1 i * (biasConst R k.val / n) := by
      apply Finset.sum_le_sum
      intro i _
      have hw := hδ.le.trans (hη.weight i)
      rw [← mul_sub, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (binomial_bias hn (k.isLt.trans_le hℓ)
        (hδ.le.trans (hη.rate i)) (hη.rate_le i) hR) hw
    _ ≤ _ := by
      rw [← Finset.sum_mul, hη.total, one_mul]
      exact div_le_div_of_nonneg_right hm (by positivity)

private theorem shrink_scale (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D * Real.sqrt (Real.log n / n) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ht.sqrt.const_mul D
  rw [Real.sqrt_zero, mul_zero] at h
  exact h.eventually (ge_mem_nhds zero_lt_one)

private theorem scaled_tail {n M B : ℝ} (hn : 0 < n) (hl : 0 ≤ Real.log n)
    (hM : 0 < M) (hB : 0 < B) :
    Real.exp (-(n * (Real.sqrt (B*M) * Real.sqrt (Real.log n / n))^2) / B) = n^(-M) := by
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.rpow_def_of_pos hn]
  congr 1
  field_simp

private theorem inverse_le_scale {n : ℝ} (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) :
    1 / n ≤ Real.sqrt (Real.log n / n) := by
  have hp : 0 < n := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, one_pow, sq, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one hp).mpr hn |>.trans hl) hp.le

private theorem tail_union (x y z : Fin (2*ℓ) → ℝ) {t r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ i, 2*t + |z i - y i| ≤ r) :
    (if r < dist x y then 1 else 0 : ℝ) ≤
      ∑ i, if 2*t < |x i - z i| then 1 else 0 := by
  have hp (i : Fin (2*ℓ)) : (0:ℝ) ≤ if 2*t < |x i - z i| then 1 else 0 := by
    split <;> simp
  split
  next hd =>
    have hex : ∃ i, 2*t < |x i - z i| := by
      by_contra! h
      apply hd.not_ge
      apply (dist_pi_le_iff hr).mpr
      intro i
      rw [Real.dist_eq]
      exact (abs_sub_le _ (z i) _).trans ((add_le_add_left (h i) _).trans (hb i))
    obtain ⟨i, hi⟩ := hex
    simpa only [ite_eq_left hi] using Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ i)
  next => exact Finset.sum_nonneg fun i _ => hp i

/-- Uniform concentration of the vector of empirical degree frequencies
at every prescribed polynomial failure exponent. -/
theorem histogram_concentration [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) :
    ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η → |τ| ≤ 1 →
        graphAvg (n:=n) η τ (fun g =>
          if C * Real.sqrt (Real.log n / n) < dist (histogram ℓ g) (first η)
          then 1 else 0) ≤ C * (n:ℝ)^(-M) := by
  intro M hM
  let B := 64 * (1 + 2*R^2/δ)^2
  let D := Real.sqrt (B*M)
  let C := 2*D + totalBias ℓ R + ((2*ℓ:ℕ):ℝ)*4
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hr := hδ.le.trans hR
  have hsum : 0 ≤ totalBias ℓ R := Finset.sum_nonneg fun _ _ => nonneg_bias hr _
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  have hnlim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_ge_atTop (2*ℓ), hnlim.eventually
      (eventually_ge_atTop R), hnlim.eventually (eventually_ge_atTop (1 + 2*R^2/δ)),
      (Real.tendsto_log_atTop.comp hnlim).eventually (eventually_ge_atTop 1),
      shrink_scale D] with n hn hnℓ hnR hnr hlog hsmall
  intro η τ hη hτ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlog' : 1 ≤ Real.log n := hlog
  let s := Real.sqrt (Real.log n / n)
  let z := fun i : Fin (2*ℓ) => graphAvg (n:=n) η τ (freq i.val)
  let F := fun (i : Fin (2*ℓ)) (g : Graph n) =>
    if 2*(D*s) < |freq i.val g - z i| then (1:ℝ) else 0
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hdom : 2*D + totalBias ℓ R ≤ C := le_add_of_nonneg_right (by positivity)
  have hmean (i : Fin (2*ℓ)) : 2*(D*s) + |z i - first η i| ≤ C*s := by
    have hm : |z i - first η i| ≤ totalBias ℓ R / n :=
      mean_bias hδ hη τ hn hnℓ hr hnR i
    have hsmall' : 1 / (n:ℝ) ≤ s := inverse_le_scale hn1 hlog'
    rw [show totalBias ℓ R / n = totalBias ℓ R * (1/(n:ℝ)) by ring] at hm
    linarith only [hm, mul_le_mul_of_nonneg_left hsmall' hsum, mul_le_mul_of_nonneg_right hdom hs]
  have htail (i : Fin (2*ℓ)) : graphAvg η τ (F i) ≤ 4 * (n:ℝ)^(-M) := by
    refine (freq_tail hδ hη hτ hnr (mul_nonneg hD.le hs) hsmall i.val).trans_eq ?_
    exact congrArg (fun x => 4*x) (scaled_tail hn' (zero_le_one.trans hlog') hM hB)
  calc
    _ ≤ graphAvg η τ (fun g => ∑ i, F i g) := by
      apply graph_mono hδ hη hτ (show 2*R^2/δ ≤ (n:ℝ) from
        (le_add_of_nonneg_left zero_le_one).trans hnr)
      intro g
      exact tail_union (histogram ℓ g) (first η) z (mul_nonneg hC.le hs) hmean
    _ = ∑ i, graphAvg η τ (F i) := graph_sum η τ F
    _ ≤ ∑ _ : Fin (2*ℓ), 4 * (n:ℝ)^(-M) := Finset.sum_le_sum fun i _ => htail i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end GraphClustering.Degree
end
