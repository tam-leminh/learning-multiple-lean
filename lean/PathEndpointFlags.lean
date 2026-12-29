module

public import PathEndpoint
public import LocalMarginal

/-! The exact conditional degree law on a fixed core with arbitrary
observed edge flags. This also covers observed absences along the path. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {n ℓ : ℕ} {V : Type} [Fintype V] [LinearOrder V] {E : Finset (V × V)}

def flags (E : Finset (V × V)) (f : V ↪ Fin n) (g : Graph n) (e : ↥E) :=
  g (coreEdge f e)

def internal (E : Finset (V × V)) (b : ↥E → Bool) (i : V) : ℕ :=
  ∑ e : ↥E, if (i = e.val.1 ∨ i = e.val.2) ∧ b e = true then 1 else 0

theorem degree_flags (hE : Simple E) (f : V ↪ Fin n) {g : Graph n} (hg : Path.Upper g)
    (i : V) :
    Degree.degree g (f i) = internal E (flags E f g) i +
      (extraDegree E (fun e => g (coreEdge f e)) i + starCount (fun p => g (starEdge f p)) i) := by
  let D (e : Edge n) := if (e.1 = f i ∨ e.2 = f i) ∧ g e = true then (1:ℕ) else 0
  have hoff (e : Edge n) (h : e ∉ Set.range (coord E f)) : D e = 0 := by
    unfold D
    split
    · rename_i h'
      exact (h (coord_range E f i e (hg _ _ h'.2) h'.1)).elim
    · rfl
  have hs : Degree.degree g (f i) = ∑ p, D (coord E f p) :=
    (Fintype.sum_of_injective (coord E f) (coord_inj hE f) _ D hoff (fun _ => rfl)).symm
  rw [hs, Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    simp only [D, coord, flags, coreEdge, incident_sort, EmbeddingLike.apply_eq_iff_eq]
    rfl
  · congr 1
    · refine sum_congr rfl fun e _ => ?_
      simp only [D, coord, coreEdge, incident_sort, EmbeddingLike.apply_eq_iff_eq]
      rfl
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      have hn := fun v => Ne.symm (outside_ne f j v)
      simp [D, coord, starEdge, incident_sort, hn, ite_and]
      rfl


def countVector (E : Finset (V × V)) (b : ↥E → Bool)
    (t : ↥(missing E) → Bool) (u : Out n V × V → Bool) (i : V) :=
  internal E b i + (extraDegree E t i + starCount u i)

def flagWeight (n : ℕ) (η : Param ℓ) (τ : ℝ) (x : V → Label ℓ)
    (E : Finset (V × V)) (b : ↥E → Bool) :=
  ∏ e, coin (rate η τ (x e.val.1) (x e.val.2) / n) (b e)

def tagged (f : V ↪ Fin n) (E : Finset (V × V)) (b : ↥E → Bool)
    (H : (V → ℕ) → ℝ) (g : Graph n) :=
  if flags E f g = b then H (fun i => Degree.degree g (f i)) else 0

private theorem coins_pinned (hE : Simple E) (b : ↥E → Bool) (f : V ↪ Fin n)
    (η : Param ℓ) (τ : ℝ) (z : Fin n → Label ℓ) (H : (V → ℕ) → ℝ) :
    edgeAvg (edgeRate η τ z) (tagged f E b H) =
    flagWeight n η τ (z ∘ f) E b *
    ∑ y : (↥(missing E) ⊕ (Out n V × V)) → Bool,
      (∏ p, coin (edgeRate η τ z (coord E f (.inr p))) (y p)) *
      H (countVector E b (fun e => y (.inl e)) (fun p => y (.inr p))) := by
  let F (a : ↥E → Bool) (y : (↥(missing E) ⊕ (Out n V × V)) → Bool) : ℝ :=
    if a = b then H (countVector E a (fun e => y (.inl e)) (fun p => y (.inr p))) else 0
  let w (p : Coords n E) := coin (edgeRate η τ z (coord E f p))
  let G (y : Coords n E → Bool) := F (fun e => y (.inl e)) (fun e => y (.inr e))
  let a : Coords n E ↪ Edge n := ⟨coord E f, coord_inj hE f⟩
  refine Eq.trans ?_ (Eq.trans (sum_restrict a (fun e => coin (edgeRate η τ z e))
    (fun _ => coin_total _) G) (Eq.trans (sum_reindex (Equiv.refl _) w F) ?_))
  · unfold edgeAvg
    refine sum_congr rfl fun g _ => ?_
    by_cases h : (∏ e, coin (edgeRate η τ z e) (g e)) = 0
    · simp only [h,zero_mul]
    have hg := Path.graph_support η τ z g h
    simp only [tagged, degree_flags hE f hg]
    rfl
  rw [sum_eq_single b]
  · congr 1
    · refine prod_congr rfl fun e _ => ?_
      change coin (edgeRate η τ z (sortEdge (f e.val.1) (f e.val.2))) (b e) = _
      rw [sort_rate _ _ _ _ _ (f.injective.ne (pair_ne hE e.property))]
      rfl
    · simp only [F,ite_true]
      rfl
  · intro a _ ha
    simp [F, ha]
  · simp

def givenLabels (n : ℕ) (η : Param ℓ) (τ : ℝ) (x : V → Label ℓ)
    (E : Finset (V × V)) (b : ↥E → Bool) (H : (V → ℕ) → ℝ)
    (t : ↥(missing E) → Bool) (w : Out n V → Label ℓ) : ℝ :=
  ∑ u : Out n V × V → Bool,
    (∏ p : Out n V × V, coin (rate η τ (x p.2) (w p.1) / n) (u p)) *
    H (countVector E b t u)

theorem fixed_coins (hE : Simple E) (b : ↥E → Bool) (f : V ↪ Fin n)
    (η : Param ℓ) (τ : ℝ) (z : Fin n → Label ℓ) (H : (V → ℕ) → ℝ) :
    edgeAvg (edgeRate η τ z) (tagged f E b H) =
    flagWeight n η τ (z ∘ f) E b *
    ∑ t : ↥(missing E) → Bool, extraWeight n η τ E (z ∘ f) t *
      givenLabels n η τ (z ∘ f) E b H t (z ∘ outside f) := by
  let F (t : ↥(missing E) → Bool) (u : Out n V × V → Bool) : ℝ := H (countVector E b t u)
  let w (p : ↥(missing E) ⊕ (Out n V × V)) :=
    coin (edgeRate η τ z (coord E f (.inr p)))
  rw [coins_pinned hE]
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

end GraphClustering.Path.Endpoint
end

