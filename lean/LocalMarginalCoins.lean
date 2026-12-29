module

public import LocalMarginalDegree

/-! The conditional graph law with fixed labels. The finite sum over
additional internal edges is retained, so the event need not be induced. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree
open scoped Classical
namespace GraphClustering.LocalLaw

variable {n ℓ : ℕ} {V : Type} [Fintype V] [LinearOrder V] {E : Finset (V × V)}

theorem sort_rate (η : Param ℓ) (τ : ℝ) (z : Fin n → Label ℓ)
    (a b : Fin n) (h : a ≠ b) :
    edgeRate η τ z (sortEdge a b) = rate η τ (z a) (z b) / n := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [sortEdge, min_eq_left h.le, max_eq_right h.le, rate, div_div]
    simp [edgeRate, h]
  · rw [sortEdge, min_eq_right h.le, max_eq_left h.le, rate, div_div]
    simp only [edgeRate, ite_eq_left h, mul_comm (η.2 (z b).1) (η.2 (z a).1),
      eq_comm (a := (z b).2)]

def extraWeight (n : ℕ) (η : Param ℓ) (τ : ℝ) (E : Finset (V × V))
    (x : V → Label ℓ) (t : ↥(missing E) → Bool) : ℝ :=
  ∏ e, coin (rate η τ (x e.val.1) (x e.val.2) / n) (t e)

/-- Outside stars before summing their central labels. -/
def starFixed (n : ℕ) (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (d : V → ℕ)
    (x : V → Label ℓ) (t : ↥(missing E) → Bool) (w : Out n V → Label ℓ) : ℝ :=
  ∑ u : Out n V × V → Bool,
    (∏ p : Out n V × V, coin (rate η τ (x p.2) (w p.1) / n) (u p)) *
    if ∀ i, extraDegree E t i + starCount u i = d i then 1 else 0

private theorem reduce_coins (hE : Simple E) (d : V → ℕ) (f : V ↪ Fin n)
    (η : Param ℓ) (τ : ℝ) (z : Fin n → Label ℓ) :
    edgeAvg (edgeRate η τ z) (fun g => if occurs E d f g then 1 else 0) =
    ∑ y : Coords n E → Bool, (∏ p, coin (edgeRate η τ z (coord E f p)) (y p)) *
      if localEvent E d y then 1 else 0 := by
  let F (y : Coords n E → Bool) : ℝ := if localEvent E d y then 1 else 0
  let a : Coords n E ↪ Edge n := ⟨coord E f, coord_inj hE f⟩
  refine Eq.trans ?_ (sum_restrict a (fun e => coin (edgeRate η τ z e))
    (fun _ => coin_total _) F)
  unfold edgeAvg
  refine sum_congr rfl fun g _ => ?_
  by_cases h : (∏ e, coin (edgeRate η τ z e) (g e)) = 0
  · simp only [h, zero_mul]
  · have hg := Path.graph_support η τ z g h
    simp only [F, occurs_iff hE d f hg]
    rfl

private theorem coins_after_required (hE : Simple E) (d : V → ℕ) (f : V ↪ Fin n)
    (η : Param ℓ) (τ : ℝ) (z : Fin n → Label ℓ) :
    edgeAvg (edgeRate η τ z) (fun g => if occurs E d f g then 1 else 0) =
    (∏ e ∈ E, rate η τ (z (f e.1)) (z (f e.2)) / n) *
    ∑ y : (↥(missing E) ⊕ (Out n V × V)) → Bool,
      (∏ p, coin (edgeRate η τ z (coord E f (.inr p))) (y p)) *
      if ∀ i, extraDegree E (fun e => y (.inl e)) i +
        starCount (fun p => y (.inr p)) i = d i then 1 else 0 := by
  let F (a : ↥E → Bool) (y : (↥(missing E) ⊕ (Out n V × V)) → Bool) : ℝ :=
    if a = (fun _ => true) ∧ ∀ i, extraDegree E (fun e => y (.inl e)) i +
      starCount (fun p => y (.inr p)) i = d i then 1 else 0
  let w (p : Coords n E) := coin (edgeRate η τ z (coord E f p))
  rw [reduce_coins hE]
  refine Eq.trans ?_ (Eq.trans (sum_reindex (Equiv.refl _) w F) ?_)
  · refine sum_congr rfl fun y _ => ?_
    simp only [localEvent, F, Equiv.refl_apply, w]
    congr 1
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [sum_eq_single (fun _ => true)]
  · congr 1
    · rw [← prod_attach E]
      refine prod_congr rfl fun a _ => ?_
      change coin (edgeRate η τ z (sortEdge (f a.val.1) (f a.val.2))) true = _
      rw [sort_rate _ _ _ _ _ (f.injective.ne (pair_ne hE a.property))]
      rfl
    · refine sum_congr rfl fun y _ => ?_
      simp only [F, true_and]
      rfl
  · intro a _ ha
    simp [F, ha]
  · simp

theorem conditional_graph (hE : Simple E) (d : V → ℕ) (f : V ↪ Fin n)
    (η : Param ℓ) (τ : ℝ) (z : Fin n → Label ℓ) :
    edgeAvg (edgeRate η τ z) (fun g => if occurs E d f g then 1 else 0) =
    (∏ e ∈ E, rate η τ (z (f e.1)) (z (f e.2)) / n) *
    ∑ t : ↥(missing E) → Bool, extraWeight n η τ E (z ∘ f) t *
      starFixed n η τ E d (z ∘ f) t (z ∘ outside f) := by
  let F (t : ↥(missing E) → Bool) (u : Out n V × V → Bool) : ℝ :=
    if ∀ i, extraDegree E t i + starCount u i = d i then 1 else 0
  let w (p : ↥(missing E) ⊕ (Out n V × V)) :=
    coin (edgeRate η τ z (coord E f (.inr p)))
  rw [coins_after_required hE]
  congr 1
  refine Eq.trans ?_ (Eq.trans (sum_reindex (Equiv.refl _) w F) ?_)
  · rfl
  refine sum_congr rfl fun t _ => ?_
  congr 1
  · refine prod_congr rfl fun e _ => ?_
    have h := (mem_filter.mp e.property).2.1
    change coin (edgeRate η τ z (sortEdge (f _) (f _))) (t e) = _
    rw [sort_rate _ _ _ _ _ (f.injective.ne h.ne)]
    rfl
  · refine sum_congr rfl fun u _ => ?_
    congr 1
    refine prod_congr rfl fun p _ => ?_
    change coin (edgeRate η τ z (sortEdge (outside f p.1) (f p.2))) (u p) = _
    rw [sortEdge_swap, sort_rate _ _ _ _ _ (outside_ne f _ _).symm]
    rfl

end GraphClustering.LocalLaw
end

