module

public import PathEndpointFlags

/-! Conditioning on a subgraph with specified vertex labels and all
of its edge flags, with the remaining internal and outside edges random. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {n ℓ : ℕ} {V : Type} [Fintype V] [LinearOrder V] {E : Finset (V × V)}

def padded (E : Finset (V × V)) (b : ↥E → Bool) (i j : V)
    (F : ℕ → ℕ → ℝ) (t : ↥(missing E) → Bool) (k l : ℕ) :=
  F (internal E b i + (extraDegree E t i + k)) (internal E b j + (extraDegree E t j + l))

theorem average_labels (n : ℕ) (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (b : ↥E → Bool)
    (x : V → Label ℓ) (t : ↥(missing E) → Bool) (i j : V) (T : ℕ → ℕ → ℝ) :
    (∑ w : Out n V → Label ℓ, (∏ j, labelWeight η (w j)) *
      givenLabels n η τ x E b (fun D => T (D i) (D j)) t w) =
      draws (starMass n η τ x) (fun v => bit (v i)) (fun v => bit (v j))
        (n - Fintype.card V) (padded E b i j T t) := by
  let D (u : Out n V × V → Bool) : ℝ :=
    T (countVector E b t u i) (countVector E b t u j)
  let F (u : Out n V × V → Bool) (j : Out n V) (a : Label ℓ) :=
    labelWeight η a * ∏ i, coin (rate η τ (x i) a / n) (u (j,i))
  calc
    _ = ∑ u : Out n V × V → Bool, (∏ j, ∑ a, F u j a) * D u := by
      simp only [givenLabels, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [Fintype.prod_sum (κ := fun _ => Label ℓ) (F u), sum_mul]
      refine sum_congr rfl fun w _ => ?_
      rw [Fintype.prod_prod_type, ← mul_assoc, ← prod_mul_distrib]
    _ = _ := by
      unfold draws
      apply Fintype.sum_equiv (Equiv.curry (Out n V) V Bool)
      intro u
      rfl

/-- A normalized conditional expectation even when the conditioning event
has zero mass. On positive-mass events it equals the ratio below. -/
def givenFlags (n : ℕ) (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (b : ↥E → Bool)
    (x : V → Label ℓ) (i j : V) (T : ℕ → ℕ → ℝ) :=
  ∑ t, extraWeight n η τ E x t *
    draws (starMass n η τ x) (fun v => bit (v i)) (fun v => bit (v j))
      (n - Fintype.card V) (padded E b i j T t)

def pinned (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (b : ↥E → Bool)
    (x : V → Label ℓ) (f : V ↪ Fin n) (i j : V) (T : ℕ → ℕ → ℝ) :=
  jointAvg η τ fun z g => if z ∘ f = x ∧ flags E f g = b then
    T (Degree.degree g (f i)) (Degree.degree g (f j)) else 0

theorem pinned_eq (η : Param ℓ) (τ : ℝ) (hE : Simple E) (b : ↥E → Bool)
    (x : V → Label ℓ) (f : V ↪ Fin n) (i j : V) (T : ℕ → ℕ → ℝ) :
    pinned η τ E b x f i j T =
      (∏ i, labelWeight η (x i)) * flagWeight n η τ x E b *
      givenFlags n η τ E b x i j T := by
  let c := flagWeight n η τ x E b
  let W (w : Out n V → Label ℓ) := ∑ t, extraWeight n η τ E x t *
    givenLabels n η τ x E b (fun D => T (D i) (D j)) t w
  let F (z : V → Label ℓ) (w : Out n V → Label ℓ) := if z = x then c * W w else 0
  unfold pinned jointAvg
  refine Eq.trans ?_ (Eq.trans (sum_reindex (splitVertices f) (fun _ => labelWeight η) F) ?_)
  · refine sum_congr rfl fun z _ => ?_
    apply congrArg ((∏ i, labelWeight η (z i)) * ·)
    change edgeAvg (edgeRate η τ z) _ = F (z ∘ f) (z ∘ outside f)
    by_cases hz : z ∘ f = x
    · simp only [F, hz, ite_true, true_and]
      unfold c W
      rw [← hz]
      exact fixed_coins hE b f η τ z (fun D => T (D i) (D j))
    · simp [F, hz, edgeAvg]
  · rw [sum_eq_single x]
    · simp only [F, ite_true, mul_left_comm _ c, ← mul_sum]
      rw [mul_assoc, mul_left_comm c]
      congr 2
      unfold W givenFlags
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← average_labels, mul_sum]
      exact sum_congr rfl fun w _ => mul_left_comm _ _ _
    · intro z _ hz
      simp [F, hz]
    · simp

end GraphClustering.Path.Endpoint
end

