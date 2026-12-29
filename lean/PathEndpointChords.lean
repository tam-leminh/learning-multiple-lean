module

public import PathEndpointLaw

/-! The expected number of unobserved internal edges incident to a
particular endpoint is at most the core size times the uniform edge cap. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {n ℓ : ℕ} {V : Type} [Fintype V] [LinearOrder V] {E : Finset (V × V)}

variable {η : Param ℓ} {δ R τ B : ℝ} {T : ℕ → ℕ → ℝ}

theorem extra_total (n : ℕ) (η : Param ℓ) (τ : ℝ) (x : V → Label ℓ) (E : Finset (V × V)) :
    ∑ t, extraWeight n η τ E x t = 1 :=
  product_total (w := fun e : ↥(missing E) => coin (rate η τ (x e.val.1) (x e.val.2) / n))
    (fun _ => coin_total _)

theorem extra_nn (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1) (hn : cap δ R ≤ n)
    (x : V → Label ℓ) (E : Finset (V × V)) (t : ↥(missing E) → Bool) :
    0 ≤ extraWeight n η τ E x t := by
  refine prod_nonneg fun e _ => ?_
  have h := rate_range hδ hη ht (x e.val.1) (x e.val.2)
  unfold coin
  split
  · exact div_nonneg h.1 (Nat.cast_nonneg _)
  · exact sub_nonneg.mpr (div_le_one_of_le₀ (h.2.trans ((le_max_left _ _).trans hn))
      (Nat.cast_nonneg _))

theorem extra_mean (n : ℕ) (η : Param ℓ) (τ : ℝ) (x : V → Label ℓ) (E : Finset (V × V))
    (e : ↥(missing E)) :
    (∑ t, extraWeight n η τ E x t * (if t e then 1 else 0)) =
      rate η τ (x e.val.1) (x e.val.2) / n := by
  let a : Unit ↪ ↥(missing E) := ⟨fun _ => e, fun _ _ _ => Subsingleton.elim _ _⟩
  let w (e : ↥(missing E)) := coin (rate η τ (x e.val.1) (x e.val.2) / n)
  refine (sum_restrict a w (fun _ => coin_total _)
    (fun u => if u () then 1 else 0)).trans ?_
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp]
  simp [Equiv.funUnique,w,coin]
  rfl

def incident (E : Finset (V × V)) (i : V) :=
  univ.filter fun e : ↥(missing E) => i = e.val.1 ∨ i = e.val.2

theorem incident_card (E : Finset (V × V)) (i : V) : (incident E i).card ≤ Fintype.card V := by
  let w (e : ↥(missing E)) := if i = e.val.1 then e.val.2 else e.val.1
  rw [← card_univ]
  apply card_le_card_of_injOn w (fun _ _ => mem_univ _)
  intro a ha b hb he
  have h₁ := (mem_filter.mp a.property).2.1
  have h₂ := (mem_filter.mp b.property).2.1
  have h₃ := (mem_filter.mp ha).2
  have h₄ := (mem_filter.mp hb).2
  apply Subtype.ext
  apply Prod.ext
  · unfold w at he
    split_ifs at he <;> grind
  · unfold w at he
    split_ifs at he <;> grind

theorem extra_bound (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (n : ℕ) (x : V → Label ℓ) (E : Finset (V × V)) (i : V) :
    (∑ t, extraWeight n η τ E x t * extraDegree E t i) ≤
      Fintype.card V * (cap δ R / n) := by
  have h (t : ↥(missing E) → Bool) : (extraDegree E t i : ℝ) =
      ∑ e ∈ incident E i, if t e then 1 else 0 := by
    rw [incident, sum_filter, extraDegree, Nat.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [ite_and, Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp only [h, mul_sum]
  rw [sum_comm]
  have hpos : 0 ≤ cap δ R / n :=
    div_nonneg ((by positivity : 0 ≤ 2 * R ^ 2 / δ).trans (le_max_left _ _)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _ ∈ incident E i, cap δ R / n := by
      refine sum_le_sum fun e _ => ?_
      rw [extra_mean]
      exact div_le_div_of_nonneg_right ((rate_range hδ hη ht _ _).2.trans (le_max_left _ _))
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (incident_card E i)) hpos

end GraphClustering.Path.Endpoint
end

