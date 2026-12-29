module
public import PathWalkAux

/-! Appendix N. One polynomial in the path weights with a bounded
endpoint coefficient. Extra edges are indexed by a fixed subset of
the endpoint slots so repetitions count only once. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree GraphClustering.Path.Basis Finset MeasureTheory Filter
open scoped Classical

abbrev Family (n L K : ℕ) := Fin K → Seg n L
abbrev Coeff (n ℓ L K : ℕ) :=
  Family n L K → (Fin n → Label ℓ) → Graph n → Aux n ℓ → ℝ
variable {ℓ n L K : ℕ} {H B δ R ρ τ D : ℝ} {η : Param ℓ}
  {o : Option (Fin n)} {a : Mask K} {F : Coeff n ℓ L K} {t : Fin K → ℝ}
  {Q : Fin ℓ → Measure ℝ}

structure Controlled (o : Option (Fin n)) (a : Mask K) (H : ℝ)
    (F : Coeff n ℓ L K) : Prop where
  measurable : ∀ p x g, Measurable (F p x g)
  bounded : ∀ p x g u, (∀ i j, (u i).2 j ∈ Set.Icc (0:ℝ) 2) → |F p x g u| ≤ H
  locality : ∀ p u, Local p (fun x g => F p x g u)
  support : ∀ p, ¬Good p o a → ∀ x g u, F p x g u = 0

def values (η : Param ℓ) (o : Option (Fin n)) (a : Mask K) (t : Fin K → ℝ)
    (F : Coeff n ℓ L K) (p : Family n L K) (x : Fin n → Label ℓ)
    (g : Graph n) (u : Aux n ℓ) : ℝ :=
  F p x g u * indicator g p o a * ∏ k, weight η x g (t k) (p k)

def poly (η : Param ℓ) (o : Option (Fin n)) (a : Mask K) (t : Fin K → ℝ)
    (F : Coeff n ℓ L K) (d : Fin n → Draw n ℓ) : ℝ :=
  ∑ p, values η o a t F p (lbl d) (drawGraph d) (auxAt d)

def mu (η : Param ℓ) (τ : ℝ) (Q : Fin ℓ → Measure ℝ) (o : Option (Fin n))
    (a : Mask K) (t : Fin K → ℝ) (F : Coeff n ℓ L K) (p : Family n L K) : ℝ :=
  avg η τ (fun x g => (∫ u, F p x g u ∂auxLaw η Q) * indicator g p o a *
    ∏ k, weight η x g (t k) (p k))

theorem controlled_local (h : Controlled o a H F) (p : Family n L K)
    (η : Param ℓ) (Q : Fin ℓ → Measure ℝ) :
    Local p (fun x g => ∫ u, F p x g u ∂auxLaw η Q) := by
  intro x g g' hg hg' he
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => h.locality p u x g g' hg hg' he)

theorem mu_eq_zero (h : Controlled o a H F) (p : Family n L K) (hp : ¬ Good p o a) :
    mu η τ Q o a t F p = 0 := by
  simp [mu, avg, edgeAvg, h.support p hp]

variable [NeZero ℓ] [∀ i, IsProbabilityMeasure (Q i)]

theorem coeff_integrable (h : Controlled o a H F)
    (hδ : 0 < δ) (hη : InBox δ R η)
    (hQ : ∀ j, ∀ᵐ b ∂Q j, b ∈ Set.Icc (0:ℝ) 2) (p : Family n L K)
    (x : Fin n → Label ℓ) (g : Graph n) :
    Integrable (F p x g) (auxLaw η Q) ∧ |∫ u, F p x g u ∂auxLaw η Q| ≤ H := by
  have := auxLaw_prob (n := n) (Q := Q) hδ hη
  have hb : ∀ᵐ u ∂auxLaw η Q, ‖F p x g u‖ ≤ H := by
    filter_upwards [auxLaw_support (n := n) hδ hη hQ] with u hu
    exact (Real.norm_eq_abs _).trans_le (h.bounded p x g u hu)
  refine ⟨Integrable.of_bound (h.measurable p x g).aestronglyMeasurable H hb, ?_⟩
  simpa using norm_integral_le_of_norm_le_const hb

end GraphClustering.Path.Walk
end
