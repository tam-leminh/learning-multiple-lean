module
public import PathWalkPoly

/-! Uniform bounds for the entire path polynomial and its part with positive excess. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree GraphClustering.Path.Basis Finset MeasureTheory Filter
open scoped Classical


variable {ℓ n L K : ℕ} {H B δ R ρ τ D : ℝ} {η : Param ℓ}
  {o : Option (Fin n)} {a : Mask K} {F : Coeff n ℓ L K} {t : Fin K → ℝ}
  {Q : Fin ℓ → Measure ℝ}

def Budget (η : Param ℓ) (τ B : ℝ) (Q : Fin ℓ → Measure ℝ) (n L K : ℕ) (H D : ℝ) : Prop :=
  ∀ {o : Option (Fin n)} {a : Mask K} {t : Fin K → ℝ} {F : Coeff n ℓ L K},
    (∀ k, |t k| ≤ Pattern.interactionCap η B) → Controlled o a H F →
    (∑ p, |mu η τ Q o a t F p|) ≤ D * (if o.isSome then 1 else (n:ℝ)) ∧
    (∑ p with 0 < excess p o a, |mu η τ Q o a t F p|) ≤ D

def Uniform (ℓ K : ℕ) (δ R B ρ H D : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η →
    |τ| ≤ 1 - ρ → cg η * τ^2 ≤ B →
    ∀ (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)],
    (∀ i, ∀ᵐ x ∂Q i, x ∈ Set.Icc (0:ℝ) 2) →
    ∀ L : ℕ, (1 < L → 1 < (n:ℝ) * B^(3*(L-1))) → Budget η τ B Q n L K H D

def Estimates (ℓ : ℕ) (δ R B ρ : ℝ) : Prop :=
  ∀ K : ℕ, 0 < K → ∀ H : ℝ, ∃ D : ℝ, 1 ≤ D ∧ Uniform ℓ K δ R B ρ H D

def Integrated (η : Param ℓ) (τ : ℝ) (Q : Fin ℓ → Measure ℝ) (n : ℕ) : Prop :=
  ∀ {K L : ℕ} {o : Option (Fin n)} {a : Mask K} {t : Fin K → ℝ} {H : ℝ}
    {F : Coeff n ℓ L K}, Controlled o a H F →
    Integrable (poly η o a t F) (Measure.pi (drawLaw η τ Q)) ∧
    (∫ d, poly η o a t F d ∂Measure.pi (drawLaw η τ Q)) = ∑ p, mu η τ Q o a t F p

theorem Budget.bound (hb : Budget η τ B Q n L K H D) (hi : Integrated η τ Q n)
    (ht : ∀ k, |t k| ≤ Pattern.interactionCap η B) (hf : Controlled o a H F) :
    |∫ d, poly η o a t F d ∂Measure.pi (drawLaw η τ Q)| ≤
      D * (if o.isSome then 1 else (n:ℝ)) := by
  rw [(hi hf).2]
  exact (abs_sum_le_sum_abs _ _).trans (hb ht hf).1

theorem Budget.cyclic (hb : Budget η τ B Q n L K H D) (hi : Integrated η τ Q n)
    (ht : ∀ k, |t k| ≤ Pattern.interactionCap η B) (hf : Controlled o a H F)
    (hc : ∀ p, ¬ 0 < excess p o a → ∀ x g u, F p x g u = 0) :
    |∫ d, poly η o a t F d ∂Measure.pi (drawLaw η τ Q)| ≤ D := by
  have h : ∑ p with 0 < excess p o a, mu η τ Q o a t F p =
      ∑ p, mu η τ Q o a t F p := by
    refine sum_subset (filter_subset _ _) fun p hp hp' => ?_
    have he : ¬ 0 < excess p o a := fun h => hp' (mem_filter.mpr ⟨hp,h⟩)
    simp [mu,avg,edgeAvg,hc p he]
  rw [(hi hf).2, ← h]
  exact (abs_sum_le_sum_abs _ _).trans (hb ht hf).2

end GraphClustering.Path.Walk
end
