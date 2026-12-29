module

public import PressureBound
public import PressureOriginalMesh

/-! Tonelli's theorem for the local field and the sum over distant centers. -/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.PairCount GraphClustering.PairCount.Original
open scoped Classical ENNReal
namespace GraphClustering.Pressure.Original

variable {n ℓ m : ℕ} {ρ b δ R : ℝ} {P : Population ℓ}
variable {d : Fin n → ℕ} {s : Fin n → Bool} {v : Fin n → ℝ}

/-- The two terms before the expectation over the second latent draw. -/
def fieldWeight (d : Fin n → ℕ) (s : Fin n → Bool) (m : ℕ) (ρ b : ℝ)
    (v : Fin n → ℝ) (h : ℝ) (j : Fin n → Label ℓ) (t : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (G ρ m (tag d s j) h) * exp (interactionSum v b s j t))

private theorem field_measurable (hr : 0 < ρ) (j : Fin n → Label ℓ) :
    Measurable (fun x : ℝ × (Fin n → ℝ) => fieldWeight d s m ρ b v x.1 j x.2) := by
  apply Measurable.ennreal_ofReal
  apply Measurable.mul ((Real.continuous_exp.comp
    (continuous_G hr m (tag d s j))).measurable.comp measurable_fst)
  unfold interactionSum
  fun_prop

private theorem postMean_const (P : Population ℓ) (d : Fin n → ℕ) (a : ℝ)
    (F : (Fin n → Label ℓ) → (Fin n → ℝ) → ℝ≥0∞) :
    postMean P d (fun j t => ENNReal.ofReal a * F j t) =
      ENNReal.ofReal a * postMean P d F := by
  rw [postMean,postMean,mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_left_comm]

private theorem postMean_integral (P : Population ℓ) (d : Fin n → ℕ) (h₀ : ℝ)
    (F : ℝ → (Fin n → Label ℓ) → (Fin n → ℝ) → ℝ≥0∞)
    (hF : ∀ j, Measurable (fun x : ℝ × (Fin n → ℝ) => F x.1 j x.2)) :
    postMean P d (fun j t => ∫⁻ h in Set.Icc (-h₀) h₀, F h j t) =
      ∫⁻ h in Set.Icc (-h₀) h₀, postMean P d (F h) := by
  have hm (j : Fin n → Label ℓ) : Measurable (fun h =>
      ENNReal.ofReal (postWeight P.η d j) * ∫⁻ t, F h j t ∂loadingLaw P.b j) :=
    measurable_const.mul ((hF j).lintegral_prod_right' (ν := loadingLaw P.b j))
  unfold postMean
  rw [lintegral_finsetSum _ (fun j _ => hm j)]
  refine sum_congr rfl fun j _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (f := fun h t => F h j t) (hF j).aemeasurable]

theorem postMean_fieldWeight [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hm : 2*m = size d) (hr : 0 < ρ) (s : Fin n → Bool) (b : ℝ) (v : Fin n → ℝ) (h : ℝ) :
    postMean P d (fieldWeight d s m ρ b v h) =
      ENNReal.ofReal (integrated (given P) d v ρ b (tanh h)) := by
  have ht : |tanh h| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh h,Real.tanh_lt_one h⟩
  rw [← postMean_paired hδ hη hm ht s ρ b v]
  simp only [paired,value_tanh hr hm (stub_card d)]
  rfl

def fields (d : Fin n → ℕ) (s : Fin n → Bool) (m : ℕ) (ρ b : ℝ)
    (v : Fin n → ℝ) (h₀ a c : ℝ) (H : Finset ℝ) (j : Fin n → Label ℓ) (t : Fin n → ℝ) :=
  ENNReal.ofReal a * (ENNReal.ofReal (√n) *
    (∫⁻ h in Set.Icc (-h₀) h₀, fieldWeight d s m ρ b v h j t)) +
  ENNReal.ofReal c * ∑ h ∈ H, fieldWeight d s m ρ b v h j t

/-- After averaging over the second labels and marks, both parts of the
bound use the same vertex product evaluated at x = tanh h. -/
theorem postMean_fields [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hm : 2*m = size d) (hr : 0 < ρ) (s : Fin n → Bool) (b : ℝ) (v : Fin n → ℝ)
    (h₀ a c : ℝ) (H : Finset ℝ) :
    postMean P d (fields d s m ρ b v h₀ a c H) =
      ENNReal.ofReal a * (ENNReal.ofReal (√n) *
        (∫⁻ h in Set.Icc (-h₀) h₀, ENNReal.ofReal (integrated (given P) d v ρ b (tanh h)))) +
      ENNReal.ofReal c * ∑ h ∈ H, ENNReal.ofReal (integrated (given P) d v ρ b (tanh h)) := by
  have hf := field_measurable (d := d) (s := s) (m := m) (b := b) (v := v) (ℓ := ℓ) hr
  have hu (j : Fin n → Label ℓ) : Measurable (fun t =>
      ENNReal.ofReal a * (ENNReal.ofReal (√n) *
        (∫⁻ h in Set.Icc (-h₀) h₀, fieldWeight d s m ρ b v h j t))) :=
    measurable_const.mul (measurable_const.mul
      ((hf j).lintegral_prod_left' (μ := volume.restrict (Set.Icc (-h₀) h₀))))
  unfold fields
  rw [postMean_add P d hu,
    postMean_const,postMean_const,postMean_const,
    postMean_integral P d h₀ (fieldWeight d s m ρ b v) hf,
    postMean_sum P d H (fieldWeight d s m ρ b v)
      (fun h j => (hf j).comp (measurable_const (a := h) |>.prodMk measurable_id))]
  simp_rw [postMean_fieldWeight hδ hη hm hr]

end GraphClustering.Pressure.Original
end
