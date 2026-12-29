module

public import LocalMarginalExact
public import LocalStars
public import LocalLimits

/-! The prescribed-degree pattern limit. Every extra internal edge has
probability tending to zero. The remaining term uses the joint law of
the exterior stars. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree
open scoped Classical
namespace GraphClustering.LocalLaw

open Filter
open scoped Topology

variable {n ℓ : ℕ} {V : Type} [Fintype V] [LinearOrder V] {E : Finset (V × V)}

variable {η : Param ℓ} {δ R τ : ℝ}

/-- Only the choice with no additional edges survives. -/
theorem extraWeight_tendsto (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (x : V → Label ℓ)
    (t : ↥(missing E) → Bool) :
    Tendsto (fun n => extraWeight n η τ E x t) atTop
      (𝓝 (if t = (fun _ => false) then 1 else 0)) := by
  let p (e : ↥(missing E)) := rate η τ (x e.val.1) (x e.val.2)
  have hc (e : ↥(missing E)) :
      Tendsto (fun n : ℕ => coin (p e / n) (t e)) atTop (𝓝 (coin 0 (t e))) := by
    have hz : Tendsto (fun n : ℕ => p e / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    cases t e
    · exact tendsto_const_nhds.sub hz
    · exact hz
  have he : (∏ e, coin 0 (t e)) = if t = (fun _ => false) then 1 else 0 := by
    split
    · rename_i ht
      simp [ht,coin]
    · rename_i ht
      obtain ⟨e,he⟩ := Function.ne_iff.mp ht
      apply prod_eq_zero (mem_univ e)
      cases he' : t e
      · exact (he he').elim
      · rfl
  rw [← he]
  exact tendsto_finsetProd univ fun e _ => hc e

theorem correction_tendsto [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (E : Finset (V × V)) (d : V → ℕ) (x : V → Label ℓ) :
    Tendsto (fun n => correction n η τ E d x) atTop
      (𝓝 (∏ i, phi (η.2 (x i).1) (d i))) := by
  let q := ∏ i, phi (η.2 (x i).1) (d i)
  let T := ↥(missing E) → Bool
  let z : T := fun _ => false
  have hs (t : T) :
      Tendsto (fun n => extraWeight n η τ E x t * residual n η τ E d x t)
        atTop (𝓝 (if t = z then q else 0)) := by
    have hw := extraWeight_tendsto η τ E x t
    by_cases h : t = z
    · have hzero (i : V) : extraDegree E t i = 0 := by simp [extraDegree, h, z]
      have hp : Tendsto (fun n => residual n η τ E d x t) atTop (𝓝 q) := by
        simp only [residual, hzero, Nat.zero_le, implies_true, ite_true, Nat.sub_zero]
        exact starProb_tendsto hδ hη ht x d
      simpa only [h, z, ite_true, one_mul] using hw.mul hp
    · by_cases hi : ∀ i, extraDegree E t i ≤ d i
      · have hp := starProb_tendsto hδ hη ht x (fun i => d i - extraDegree E t i)
        change Tendsto _ _ (𝓝 (if t = z then (1:ℝ) else 0)) at hw
        simpa only [residual, ite_eq_left hi, ite_eq_right h, zero_mul] using hw.mul hp
      · simp only [residual, ite_eq_right hi, ite_eq_right h, mul_zero]
        exact tendsto_const_nhds
  have h := tendsto_finsetSum univ fun t _ => hs t
  simpa only [sum_ite_eq', mem_univ, ite_true, correction, q] using h

def scaledMass (n : ℕ) (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (d : V → ℕ)
    (x : V → Label ℓ) : ℝ :=
  (∏ i, labelWeight η (x i)) * (∏ e ∈ E, rate η τ (x e.1) (x e.2)) *
    correction n η τ E d x

theorem occurs_scaled (hE : Simple E) (d : V → ℕ) (x : V → Label ℓ)
    (hn : 0 < n) (f : V ↪ Fin n) :
    (n : ℝ) ^ E.card *
      jointAvg η τ (fun z g => if z ∘ f = x ∧ occurs E d f g then 1 else 0) =
      scaledMass n η τ E d x := by
  rw [occurs_exact η τ hE, prod_div_distrib, prod_const, scaledMass]
  field_simp

theorem occurs_limit [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hE : Simple E) (d : V → ℕ) (x : V → Label ℓ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 (limitMass η τ E d x)) ∧
      ∀ᶠ n in atTop, ∀ f : V ↪ Fin n, (n : ℝ) ^ E.card *
        jointAvg η τ (fun z g => if z ∘ f = x ∧ occurs E d f g then 1 else 0) = r n := by
  refine ⟨fun n => scaledMass n η τ E d x, ?_, ?_⟩
  · exact (correction_tendsto hδ hη ht E d x).const_mul _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact occurs_scaled hE d x hn

theorem kernel_limit [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1) :
    KernelLimit η τ := by
  intro V hf he E hE d x
  let lo : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have h := Subsingleton.elim he lo.toDecidableEq
  subst he
  exact occurs_limit hδ hη ht hE d x

end GraphClustering.LocalLaw
end

