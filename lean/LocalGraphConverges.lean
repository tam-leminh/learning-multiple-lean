module

public import LocalAtom

/-! Finite linear combinations in probability on spaces that vary with n.
Only the eventual probability laws are needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
namespace GraphClustering.LocalLaw

variable {X : ℕ → Type} [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)}
  {F G : ∀ n, X n → ℝ} {r t : ℝ}

theorem Converges.add (hf : Converges μ F r) (hg : Converges μ G t)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) :
    Converges μ (fun n x => F n x + G n x) (r + t) := by
  intro ε hε
  have h := (hf (ε/2) (half_pos hε)).add (hg (ε/2) (half_pos hε))
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hμ] with n hn
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro x hx
  change ε < |F n x + G n x - (r+t)| at hx
  change ε/2 < |F n x - r| ∨ ε/2 < |G n x - t|
  by_contra! h'
  rw [show F n x + G n x - (r+t) = (F n x - r) + (G n x - t) by ring] at hx
  exact (not_lt_of_ge ((abs_add_le _ _).trans ((add_le_add h'.1 h'.2).trans_eq
    (add_halves ε)))) hx

theorem Converges.const_mul (hf : Converges μ F r) (c : ℝ)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) :
    Converges μ (fun n x => c * F n x) (c*r) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  have h := hf (ε / (|c| + 1)) (div_pos hε hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hμ] with n hn
  refine measureReal_mono ?_
  intro x hx
  change ε < |c * F n x - c * r| at hx
  rw [← mul_sub, abs_mul] at hx
  exact (div_lt_iff₀' hc).mpr (hx.trans_le (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)))

theorem converges_weighted_sum {α : Type*} (s : Finset α) (w : α → ℝ)
    (f : α → ∀ n, X n → ℝ) (c : α → ℝ) (hf : ∀ a, Converges μ (f a) (c a))
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) :
    Converges μ (fun n x => ∑ a ∈ s, w a * f a n x) (∑ a ∈ s, w a * c a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    simp [not_lt.mpr hε.le]
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact ((hf a).const_mul (w a) hμ).add ih hμ

theorem Converges.of_ae (hf : Converges μ F r)
    (h : ∀ n, ∀ᵐ x ∂μ n, G n x = F n x) :
    Converges μ G r := by
  intro ε hε
  refine (hf ε hε).congr' (Eventually.of_forall fun n => ?_)
  apply measureReal_congr
  filter_upwards [h n] with x hx
  simp [hx]

theorem Converges.upper (hf : Converges μ F r)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) (hle : ∀ n x, G n x ≤ F n x)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {x | r + ε < G n x}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf ε hε)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hμ] with n hn
  refine measureReal_mono ?_
  intro x hx
  change r + ε < G n x at hx
  exact ((lt_sub_iff_add_lt').mpr (hx.trans_le (hle n x))).trans_le (le_abs_self _)

end GraphClustering.LocalLaw
end
