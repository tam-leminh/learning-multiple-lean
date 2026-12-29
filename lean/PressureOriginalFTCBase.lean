module

public import PressureOriginalEmpBase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Lemma 25, Step 1. The integral of the derivative against the upper
tail of a loading gives the difference from the value at zero. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original.FTC

open MeasureTheory Real Finset LocalLaw PairTest

variable {ℓ n : ℕ} {P : Population ℓ} {v : Vertex n ℓ} {f g : ℝ → ℝ}

private theorem on_interval (hc : ContinuousOn g (Set.Icc (0:ℝ) (√2))) :
    IntegrableOn g (Set.Ioc (0:ℝ) (√2)) :=
  (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

private def layer (g : ℝ → ℝ) (b t : ℝ) :=
  g t * (if t ≤ √b then 1 else 0)

private theorem layer_indicator (g : ℝ → ℝ) (b : ℝ) :
    layer g b = (Set.Iic (√b)).indicator g := by
  funext t
  simp only [layer, Set.indicator, Set.mem_Iic, mul_ite, mul_one, mul_zero]

private theorem layer_integral
    (hd : ∀ t ∈ Set.Icc (0:ℝ) (√2), HasDerivWithinAt f (g t) (Set.Icc 0 (√2)) t)
    (hc : ContinuousOn g (Set.Icc (0:ℝ) (√2))) {b : ℝ} (hb : b ≤ 2) :
    (∫ t in Set.Ioc (0:ℝ) (√2), layer g b t) = f (√b) - f 0 := by
  have hb' := Real.sqrt_le_sqrt hb
  have h₀ := Real.sqrt_nonneg b
  have hh : Set.Icc (0:ℝ) (√b) ⊆ Set.Icc 0 (√2) := Set.Icc_subset_Icc_right hb'
  rw [layer_indicator, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic,
    inf_eq_right.mpr hb', ← intervalIntegral.integral_of_le h₀]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h₀ ?_ ?_ ?_
  · exact fun t ht => (hd t (hh ht)).continuousWithinAt.mono hh
  · intro t ht
    exact (hd t (hh (Set.mem_Icc_of_Ioo ht))).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hb'))
  · exact (hc.mono hh).intervalIntegrable_of_Icc h₀

private theorem layer_prod (P : Population ℓ) (a : Fin ℓ)
    (hc : ContinuousOn g (Set.Icc (0:ℝ) (√2))) :
    Integrable (Function.uncurry (layer g))
      ((P.b a).prod (volume.restrict (Set.Ioc (0:ℝ) (√2)))) := by
  have hi : Integrable g (volume.restrict (Set.Ioc (0:ℝ) (√2))) := on_interval hc
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≤ √p.1} :=
    measurableSet_le measurable_snd (Real.continuous_sqrt.measurable.comp measurable_fst)
  have h := (hi.comp_snd (P.b a)).indicator hm
  have he : Function.uncurry (layer g) =
      {p : ℝ × ℝ | p.2 ≤ √p.1}.indicator (fun p => g p.2) := by
    funext p
    simp only [Function.uncurry, layer, Set.indicator, Set.mem_ofPred_eq, mul_ite,
      mul_one, mul_zero]
  rw [he]
  exact h

private def freq (v : Vertex n ℓ) (k : ℕ) (t : ℝ) :=
  ∑ i, if Empirical.deg v i = k ∧ t ≤ √(v.2 i) then (1:ℝ) else 0

private def prob (P : Population ℓ) (k : ℕ) (t : ℝ) :=
  ∑ a, P.η.1 a * Degree.phi (P.η.2 a) k * ∫ b, (if t ≤ √b then 1 else (0:ℝ)) ∂P.b a

def sample (v : Vertex n ℓ) (k : ℕ) (f : ℝ → ℝ) :=
  ∑ i, if Empirical.deg v i = k then f (√(v.2 i)) else 0

def population (P : Population ℓ) (k : ℕ) (f : ℝ → ℝ) :=
  ∑ a, P.η.1 a * Degree.phi (P.η.2 a) k * ∫ b, f (√b) ∂P.b a

private theorem freq_integral
    (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) (√2), HasDerivWithinAt f (g t) (Set.Icc 0 (√2)) t)
    (hc : ContinuousOn g (Set.Icc (0:ℝ) (√2))) (k : ℕ) :
    IntegrableOn (fun t => g t * freq v k t) (Set.Ioc (0:ℝ) (√2)) ∧
    (∫ t in Set.Ioc (0:ℝ) (√2), g t * freq v k t) =
      sample v k f - f 0 * freq v k 0 := by
  let h (i : Fin n) (t : ℝ) :=
    g t * (if Empirical.deg v i = k ∧ t ≤ √(v.2 i) then 1 else 0)
  have hi (i : Fin n) (_ : i ∈ univ) : IntegrableOn (h i) (Set.Ioc 0 (√2)) := by
    by_cases he : Empirical.deg v i = k
    · have hh : h i = layer g (v.2 i) := by funext; simp [h, he, layer]
      rw [hh, layer_indicator]
      exact (on_interval hc).indicator measurableSet_Iic
    · simp [h, he, IntegrableOn]
  simp only [freq, sample, mul_sum]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : Empirical.deg v i = k
  · simpa only [h, he, true_and, ite_true, sqrt_nonneg, mul_one, layer] using
      layer_integral hd hc (hv i).2
  · simp [h, he]

private theorem prob_integral (P : Population ℓ)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) (√2), HasDerivWithinAt f (g t) (Set.Icc 0 (√2)) t)
    (hc : ContinuousOn g (Set.Icc (0:ℝ) (√2))) (k : ℕ) :
    IntegrableOn (fun t => g t * prob P k t) (Set.Ioc (0:ℝ) (√2)) ∧
    (∫ t in Set.Ioc (0:ℝ) (√2), g t * prob P k t) =
      population P k f - f 0 * prob P k 0 := by
  let h (a : Fin ℓ) (t : ℝ) := ∫ b, layer g b t ∂P.b a
  let w (a : Fin ℓ) := P.η.1 a * Degree.phi (P.η.2 a) k
  have hi (a : Fin ℓ) (_ : a ∈ univ) :
      IntegrableOn (fun t => w a * h a t) (Set.Ioc (0:ℝ) (√2)) :=
    (layer_prod P a hc).integral_prod_right.const_mul _
  have he : (fun t => g t * prob P k t) = fun t => ∑ a, w a * h a t := by
    funext t
    simp only [prob, mul_sum, h, w, layer, integral_const_mul]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, population, prob, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have ht := layer_prod P a hc
  have hf : (∫ b, f (√b) ∂P.b a) =
      f 0 + ∫ t in Set.Ioc (0:ℝ) (√2), h a t := by
    unfold h
    have hf0 : (∫ _ : ℝ, f 0 ∂P.b a) = f 0 := by simp
    have hit : Integrable (fun b => ∫ t in Set.Ioc (0:ℝ) (√2), layer g b t) (P.b a) :=
      ht.integral_prod_left
    rw [← integral_integral_swap ht, ← hf0, ← integral_add (integrable_const (f 0)) hit]
    refine integral_congr_ae ?_
    filter_upwards [P.support a] with b hb
    rw [layer_integral hd hc hb.2]
    ring
  rw [integral_const_mul, hf]
  simp only [sqrt_nonneg, ite_true, integral_const, probReal_univ, one_smul, mul_one, w]
  ring

/-- Integrating the derivative against the difference of the two tails,
with the atom at zero included through the constant term. -/
theorem integral_identity
    (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) (√2), HasDerivWithinAt f (g t) (Set.Icc 0 (√2)) t)
    (hc : ContinuousOn g (Set.Icc (0:ℝ) (√2))) (P : Population ℓ) (k : ℕ) :
    (n:ℝ)⁻¹ * sample v k f - population P k f =
      f 0 * U P v k 0 + ∫ t in Set.Ioc (0:ℝ) (√2), g t * U P v k t := by
  obtain ⟨hi,hi'⟩ := freq_integral hv hd hc k
  obtain ⟨hj,hj'⟩ := prob_integral P hd hc k
  have he (t : ℝ) : g t * U P v k t =
      (n:ℝ)⁻¹ * (g t * freq v k t) - g t * prob P k t := by
    change g t * ((n:ℝ)⁻¹ * freq v k t - prob P k t) = _
    ring
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) hj, integral_const_mul, hi', hj']
  change _ = f 0 * ((n:ℝ)⁻¹ * freq v k 0 - prob P k 0) + _
  ring

end GraphClustering.Pressure.Original.FTC
end
