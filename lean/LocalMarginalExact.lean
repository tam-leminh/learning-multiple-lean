module

public import LocalMarginalCoins

/-! Sum the outside labels and pin the selected labels. The resulting
expression is independent of the particular embedding, even before taking
the large graph limit. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree
open scoped Classical
namespace GraphClustering.LocalLaw

variable {n ℓ : ℕ} {V : Type} [Fintype V] [LinearOrder V] {E : Finset (V × V)}

def residual (n : ℕ) (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (d : V → ℕ)
    (x : V → Label ℓ) (t : ↥(missing E) → Bool) : ℝ :=
  if ∀ i, extraDegree E t i ≤ d i then
    starProb n η τ x (fun i => d i - extraDegree E t i)
  else 0

theorem sum_stars (n : ℕ) (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (d : V → ℕ)
    (x : V → Label ℓ) (t : ↥(missing E) → Bool) :
    (∑ w : Out n V → Label ℓ, (∏ j, labelWeight η (w j)) * starFixed n η τ E d x t w)
      = residual n η τ E d x t := by
  let D (u : Out n V × V → Bool) : ℝ :=
    if ∀ i, extraDegree E t i + starCount u i = d i then 1 else 0
  let F (u : Out n V × V → Bool) (j : Out n V) (a : Label ℓ) :=
    labelWeight η a * ∏ i, coin (rate η τ (x i) a / n) (u (j,i))
  calc
    _ = ∑ u : Out n V × V → Bool, (∏ j, ∑ a, F u j a) * D u := by
      simp only [starFixed, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [Fintype.prod_sum (κ := fun _ => Label ℓ) (F u), sum_mul]
      refine sum_congr rfl fun w _ => ?_
      rw [Fintype.prod_prod_type, ← mul_assoc, ← prod_mul_distrib]
    _ = _ := by
      unfold residual
      split
      · rename_i h
        unfold starProb
        apply Fintype.sum_equiv (Equiv.curry (Out n V) V Bool)
        intro u
        apply congrArg ((∏ j, ∑ a, F u j a) * ·)
        unfold D
        apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
        apply propext
        apply forall_congr'
        intro i
        change (extraDegree E t i + starCount u i = d i) ↔
          (starCount u i = d i - extraDegree E t i)
        have := h i
        omega
      · rename_i h
        apply sum_eq_zero
        intro u _
        have hu : ¬∀ i, extraDegree E t i + starCount u i = d i := by
          intro he
          exact h (fun i => by have := he i; omega)
        simp [D, hu]

def correction (n : ℕ) (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (d : V → ℕ)
    (x : V → Label ℓ) : ℝ :=
  ∑ t, extraWeight n η τ E x t * residual n η τ E d x t

theorem occurs_exact (η : Param ℓ) (τ : ℝ) (hE : Simple E) (d : V → ℕ)
    (x : V → Label ℓ) (f : V ↪ Fin n) :
    jointAvg η τ (fun z g => if z ∘ f = x ∧ occurs E d f g then 1 else 0) =
      (∏ i, labelWeight η (x i)) *
      (∏ e ∈ E, rate η τ (x e.1) (x e.2) / n) * correction n η τ E d x := by
  let c := ∏ e ∈ E, rate η τ (x e.1) (x e.2) / n
  let W (w : Out n V → Label ℓ) := ∑ t, extraWeight n η τ E x t * starFixed n η τ E d x t w
  let F (z : V → Label ℓ) (w : Out n V → Label ℓ) := if z = x then c * W w else 0
  unfold jointAvg
  refine Eq.trans ?_ (Eq.trans (sum_reindex (splitVertices f) (fun _ => labelWeight η) F) ?_)
  · refine sum_congr rfl fun z _ => ?_
    apply congrArg ((∏ i, labelWeight η (z i)) * ·)
    change edgeAvg (edgeRate η τ z) _ = F (z ∘ f) (z ∘ outside f)
    by_cases hz : z ∘ f = x
    · simp only [F, hz, ite_true, true_and]
      unfold c W
      rw [conditional_graph hE, ← hz]
      rfl
    · simp [F, hz, edgeAvg]
  · rw [sum_eq_single x]
    · simp only [F, ite_true, mul_left_comm _ c, ← mul_sum]
      rw [mul_assoc, mul_left_comm c]
      congr 2
      unfold W correction
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_stars, mul_sum]
      exact sum_congr rfl fun w _ => mul_left_comm _ _ _
    · intro z _ hz
      simp [F, hz]
    · simp

end GraphClustering.LocalLaw
end

