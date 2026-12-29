module

public import CycleSearchTail
public import Mathlib.Analysis.PSeries

/-! Appendix I, Step 2. At the critical number of networks, summing the
conditional tail bound over all candidate lists costs a constant independent
of the largest list scale. No independence across the events is required. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Cycle

open MeasureTheory Real Filter Topology

variable {m d j h : ℕ} {A B y : ℝ}

def searchSeries : ℝ := ∑' j : ℕ, 1 / (1 + (j : ℝ)) ^ 9

def searchListBound (A B y : ℝ) (d : ℕ) : ℝ :=
  A * exp d * (2 * exp (3 / 2) * exp (3 * B / 2 - y)) * searchSeries

private theorem searchSeries_le (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, 1 / (1 + (j : ℝ)) ^ 9 ≤ searchSeries := by
  have hs : Summable (fun j : ℕ => 1 / (1 + (j : ℝ)) ^ 9) := by
    have hs₀ := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := 9)).mpr (by decide))
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hs₀
  exact hs.sum_le_tsum _ (fun _ _ => by positivity)

theorem searchListBound_tendsto (A B : ℝ) (d : ℕ) :
    Tendsto (fun y => searchListBound A B y d) atTop (𝓝 0) := by
  have h := ((((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (exp (3 * B / 2))).const_mul
    (2 * exp (3 / 2))).const_mul (A * exp d)).mul_const searchSeries)
  simpa only [searchListBound, sub_eq_add_neg, exp_add, mul_zero, zero_mul] using h

/-- The factor left from the two finite harmonic sums is at most exp d. -/
theorem search_critical_cancel (hm : m = 2 * d) (j h : ℕ) :
    exp (d * (shellScale j - shellScale h)) *
      exp (-(cycleTime m j - cycleTime m h) / 2) ≤ exp d := by
  rw [← exp_add, exp_le_exp]
  have hj := (cycleTime_bounds m j).1
  have hh := (cycleTime_bounds m h).2
  have hd : (m : ℝ) = 2 * (d : ℝ) := by exact_mod_cast hm
  rw [hd] at hj hh
  unfold shellScale
  linarith only [hj, hh]

theorem search_list_product_le (hm : m = 2 * d) (hA : 0 ≤ A)
    {r : ℝ} (hr : r ≤ A * exp (d * (shellScale j - shellScale h))) :
    r * searchTailBound B y m j h ≤
      A * exp d * (2 * exp (3 / 2) * exp (3 * B / 2 - y)) / (1 + (j : ℝ)) ^ 10 := by
  refine (mul_le_mul_of_nonneg_right hr
    (show 0 ≤ searchTailBound B y m j h by unfold searchTailBound; positivity)).trans ?_
  let t := 2 * exp (3 / 2) * exp (3 * B / 2 - y)
  calc
    _ = A * (exp (d * (shellScale j - shellScale h)) *
          exp (-(cycleTime m j - cycleTime m h) / 2)) * t / (1 + (j : ℝ)) ^ 10 := by
        unfold searchTailBound t
        ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (search_critical_cancel hm j h) hA) (by unfold t; positivity)) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ι : Type*}

private theorem union_bound (s : Finset ι) (U : ι → Set Ω) (b : ι → ℝ)
    (hu : ∀ i ∈ s, μ.real (U i) ≤ b i) :
    μ.real {ω | ∃ i ∈ s, ω ∈ U i} ≤ ∑ i ∈ s, b i := by
  have he : {ω | ∃ i ∈ s, ω ∈ U i} = ⋃ i ∈ s, U i := by ext; simp
  rw [he]
  exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hu)

/-- Sum over the candidates at a fixed scale and then over the j+1 possible
prefix lengths. This is the loss of one power in the summable series. -/
private theorem search_scale_le (hm : m = 2 * d) (hA : 0 ≤ A)
    (L : ℕ → Finset ι) (bad : ℕ → ι → Set Ω)
    (hcard : ∀ h ∈ Finset.range (j+1),
      ((L h).card : ℝ) ≤ A * exp (d * (shellScale j - shellScale h)))
    (hb : ∀ h ∈ Finset.range (j+1), ∀ g ∈ L h,
      μ.real (bad h g) ≤ searchTailBound B y m j h) :
    μ.real {ω | ∃ h ∈ Finset.range (j+1), ∃ g ∈ L h, ω ∈ bad h g} ≤
      A * exp d * (2 * exp (3 / 2) * exp (3 * B / 2 - y)) * (1 / (1 + (j : ℝ)) ^ 9) := by
  let R := A * exp d * (2 * exp (3 / 2) * exp (3 * B / 2 - y))
  calc
    _ ≤ ∑ _h ∈ Finset.range (j+1), R / (1 + (j : ℝ)) ^ 10 := by
      refine union_bound _ (fun h => {ω | ∃ g ∈ L h, ω ∈ bad h g}) _ ?_
      intro h hh
      refine (union_bound (L h) (bad h) (fun _ => searchTailBound B y m j h)
        (hb h hh)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact search_list_product_le hm hA (hcard h hh)
    _ = R * (1 / (1 + (j : ℝ)) ^ 9) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        add_comm (j : ℝ) 1]
      field_simp

/-- The bound applies simultaneously to all nonempty lists up to J,
including the scales above the horizon used for the lower comparison. -/
theorem search_union_le (J : ℕ) (L : ℕ → ℕ → Finset ι) (bad : ℕ → ℕ → ι → Set Ω)
    (hm : m = 2 * d) (hA : 0 ≤ A)
    (hcard : ∀ j ∈ Finset.Icc 1 J, ∀ h ∈ Finset.range (j+1),
      ((L j h).card : ℝ) ≤ A * exp (d * (shellScale j - shellScale h)))
    (hb : ∀ j ∈ Finset.Icc 1 J, ∀ h ∈ Finset.range (j+1), ∀ g ∈ L j h,
      μ.real (bad j h g) ≤ searchTailBound B y m j h) :
    μ.real {ω | ∃ j ∈ Finset.Icc 1 J, ∃ h ∈ Finset.range (j+1),
      ∃ g ∈ L j h, ω ∈ bad j h g} ≤ searchListBound A B y d := by
  let R := A * exp d * (2 * exp (3 / 2) * exp (3 * B / 2 - y))
  let U := fun j => {ω | ∃ h ∈ Finset.range (j+1), ∃ g ∈ L j h, ω ∈ bad j h g}
  refine (union_bound (Finset.Icc 1 J) U (fun j => R * (1 / (1 + (j : ℝ)) ^ 9))
    (fun j hj => search_scale_le hm hA (L j) (bad j) (hcard j hj) (hb j hj))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (searchSeries_le J) (by unfold R; positivity)

/-- There is a single near-truth candidate at each scale. -/
theorem search_single_le (J : ℕ) (bad : ℕ → Set Ω)
    (hb : ∀ j ∈ Finset.Icc 1 J, μ.real (bad j) ≤ searchTailBound B y m j j) :
    μ.real {ω | ∃ j ∈ Finset.Icc 1 J, ω ∈ bad j} ≤ searchListBound 1 B y 0 := by
  let R := 2 * exp (3 / 2) * exp (3 * B / 2 - y)
  refine (union_bound (Finset.Icc 1 J) bad (fun j => R * (1 / (1 + (j : ℝ)) ^ 9))
    ?_).trans ?_
  · intro j hj
    refine (hb j hj).trans ?_
    simp only [searchTailBound, sub_self, neg_zero, zero_div, exp_zero, mul_one]
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by simp) (by decide)))
      (by positivity)
  · rw [← Finset.mul_sum, searchListBound, Nat.cast_zero, exp_zero, one_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (searchSeries_le J) (by unfold R; positivity)

end GraphClustering.Cycle
end
