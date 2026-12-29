module

public import CycleDiagSum
public import CycleDiagLabels

/-! The uniform residual estimate and its extension to signed labels. -/

@[expose] public section
open Finset Real MeasureTheory
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

def Estimate (C D : ℝ) : Prop :=
  ∀ {M h : ℕ} {L : ℝ} {τ ι κ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] (A : τ → Coordinate ι κ) (mix : Bool),
    1 ≤ L → Aspect ι κ C → (∀ i, Bounds M C L (A i)) →
    1 ≤ Fintype.card τ → Fintype.card τ ≤ h → cycleError M (Fintype.card ι) L ≤ 1 →
    D * (h:ℝ)^5 * cycleError M (Fintype.card ι) L ≤ 1/2 →
    (h:ℝ)^Fintype.card τ * C^Fintype.card τ * mass M mix A ≤
      2 * (D * (h:ℝ)^5 * cycleError M (Fintype.card ι) L)^((Fintype.card τ + 1)/2)

variable {C D L : ℝ} {M h : ℕ} {ι κ σ I : Type}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]

theorem Estimate.mass_bound (he : Estimate C D) (hC : 1 ≤ C)
    {τ : Type} [Fintype τ] [DecidableEq τ]
    (A : τ → Coordinate ι κ) (mix : Bool)
    (hL : 1 ≤ L) (har : Aspect ι κ C) (hA : ∀ i, Bounds M C L (A i))
    (hb : 1 ≤ Fintype.card τ) (hh : Fintype.card τ ≤ h)
    (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hs : D * (h:ℝ)^5 * cycleError M (Fintype.card ι) L ≤ 1/2) :
    mass M mix A ≤
      2 * (D * (h:ℝ)^5 * cycleError M (Fintype.card ι) L)^((Fintype.card τ + 1)/2) := by
  have hm : 0 ≤ mass M mix A :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast (hb.trans hh)
  exact (le_mul_of_one_le_left hm (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hh') (one_le_pow₀ hC))).trans (he A mix hL har hA hb hh ha hs)

variable [Fintype I]

theorem Estimate.labels (he : Estimate C D) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (τ : Type) [Fintype τ] [DecidableEq τ]
    (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ) (mix : Bool)
    (hL : 1 ≤ L) (har : Aspect ι κ C) (hA : ∀ i, Bounds M C L (A i))
    (hb : 1 ≤ Fintype.card τ) (hh : Fintype.card τ ≤ h)
    (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hs : D * (h:ℝ)^5 * cycleError M (Fintype.card ι) L ≤ 1/2)
    (hw : ∑ i, |b i| ≤ C) :
    (h:ℝ)^Fintype.card τ * |labelled τ M mix A s b| ≤
      2 * (D * (h:ℝ)^5 * cycleError M (Fintype.card ι) L)^((Fintype.card τ + 1)/2) := by
  let B := 2 * (D * (h:ℝ)^5 * cycleError M (Fintype.card ι) L)^((Fintype.card τ + 1)/2)
  have hB : 0 ≤ B := by unfold B cycleError; positivity
  have hw' : (∑ l : τ → I, ∏ i, |b (l i)|) ≤ C^Fintype.card τ := by
    rw [← Fintype.prod_sum (κ := fun _ : τ => I) (fun _ j => |b j|),
      prod_const, card_univ]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hw _
  apply le_of_mul_le_mul_left _ (show 0 < C^Fintype.card τ by positivity)
  unfold labelled
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw' hB)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul, Finset.abs_prod, mul_comm (C ^ _), mul_left_comm]
  have ht := total_le_mass M mix (A ∘ l) (s ∘ l)
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans
      (he (A ∘ l) mix hL har (fun i => hA _) hb hh ha hs))
    (prod_nonneg fun _ _ => abs_nonneg _)

end
end GraphClustering.Cycle.Diag
