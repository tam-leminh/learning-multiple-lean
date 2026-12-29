module

public import LocalAtom

/-! A second-moment criterion for a normalized sum of local occurrences.
The diagonal and other overlapping pairs are allowed a total O(n) error. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset
open scoped Topology

namespace GraphClustering.LocalLaw

section
variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {r ε : ℝ}

private theorem sum_deviation (hY : ∀ i, Integrable (Y i) μ)
    (hYY : ∀ i j, Integrable (fun v => Y i v * Y j v) μ)
    {n m q C : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hmean : (∑ i, ∫ v, Y i v ∂μ) = m)
    (hsecond : (∑ i, ∑ j, ∫ v, Y i v * Y j v ∂μ) ≤ q + C * n) :
    μ.real {v | ε < |(∑ i, Y i v) / n - r|} ≤
      (q / n ^ 2 + C / n - 2 * r * (m / n) + r ^ 2) / ε ^ 2 := by
  let Z := fun v => (∑ i, Y i v) / n
  have hi : Integrable Z μ := (integrable_finsetSum _ (fun i _ => hY i)).div_const n
  have he : (∫ v, Z v ∂μ) = m / n := by
    unfold Z
    rw [integral_div, integral_finsetSum _ (fun i _ => hY i), hmean]
  have hp (i : ι) := integrable_finsetSum univ (fun j _ => hYY i j)
  have hsq : (fun v => Z v ^ 2) =
      fun v => (∑ i, ∑ j, Y i v * Y j v) / n ^ 2 := by
    funext v
    unfold Z
    rw [div_pow, sq (∑ i, Y i v), sum_mul_sum]
  have hs : Integrable (fun v => Z v ^ 2) μ := by
    rw [hsq]
    exact (integrable_finsetSum univ (fun i _ => hp i)).div_const _
  have hs' : (∫ v, Z v ^ 2 ∂μ) ≤ q / n ^ 2 + C / n := by
    rw [hsq, integral_div, integral_finsetSum _ (fun i _ => hp i)]
    simp_rw [integral_finsetSum _ (fun j _ => hYY _ j)]
    apply le_trans (div_le_div_of_nonneg_right hsecond (sq_nonneg _))
    exact le_of_eq (by field_simp)
  have ht : (fun v => (Z v - r) ^ 2) =
      fun v => Z v ^ 2 - (2*r) * Z v + r ^ 2 := by funext v; ring
  have ha := hi.const_mul (2*r)
  have ht' : Integrable (fun v => (Z v - r) ^ 2) μ := by
    rw [ht]
    exact (hs.sub ha).add (integrable_const _)
  have hdev := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) ht' (ε ^ 2)
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg ε))
    (hdev.trans ?_)
  · intro v hv
    change ε < |Z v - r| at hv
    change ε ^ 2 ≤ (Z v - r) ^ 2
    simpa only [sq_abs] using pow_le_pow_left₀ hε.le hv.le 2
  · have hsub : Integrable (fun v => Z v ^ 2 - 2 * r * Z v) μ := hs.sub ha
    rw [ht, integral_add hsub (integrable_const _), integral_sub hs ha, integral_const_mul,
      he, integral_const, probReal_univ, one_smul]
    linarith

end

/-- First and second moments of a sum, with the ordered pairs that share a
vertex contributing at most C n to its second moment. -/
theorem converges_of_occurrences {Ω ι : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, Fintype (ι n)] {P : ∀ n, Measure (Ω n)}
    (Y : ∀ n, ι n → Ω n → ℝ) {r C : ℝ} {m q : ℕ → ℝ}
    (hme : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 r))
    (hsq : Tendsto (fun n : ℕ => q n / (n:ℝ)^2) atTop (𝓝 (r^2)))
    (he : ∀ᶠ n in atTop, IsProbabilityMeasure (P n) ∧
      (∀ i, Integrable (Y n i) (P n)) ∧
      (∀ i j, Integrable (fun v => Y n i v * Y n j v) (P n)) ∧
      (∑ i, ∫ v, Y n i v ∂(P n)) = m n ∧
      (∑ i, ∑ j, ∫ v, Y n i v * Y n j v ∂(P n)) ≤ q n + C * n) :
    Converges P (fun n v => (∑ i, Y n i v) / n) r := by
  intro ε hε
  have hl := (((hsq.add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C)).sub
    (hme.const_mul (2*r))).add_const (r^2)).div_const (ε^2)
  rw [show (r^2 + 0 - 2*r*r + r^2) / ε^2 = 0 by ring] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [he, eventually_gt_atTop 0] with n h hn
  obtain ⟨hP, hi, hij, h₁, h₂⟩ := h
  exact sum_deviation hi hij (Nat.cast_pos.mpr hn) hε h₁ h₂

end GraphClustering.LocalLaw
end
