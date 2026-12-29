module

public import PathWalkCostSteps

/-! Distinct traversals of the same edge are separate factors in the
product. Only the additional indicators are indexed by a set of edges. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk.Cost
open Degree Finset
open scoped Classical

variable {K n L ℓ : ℕ} {p : Fin K → Seg n L} {o : Option (Fin n)}
  {a : Mask K}

abbrev Traversal (p : Fin K → Seg n L) := Σ k, Fin (p k).1.val

def route (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K)
    (j : Traversal p) : ↥(support p o a) :=
  liftEdge _ (step_mem p o a j.1 j.2)

theorem raw_route (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K)
    (j : Traversal p) :
    raw (route p o a j).val = step (p j.1) j.2 := rfl

theorem route_coverage (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K)
    (e : ↥(support p o a)) : (∃ j, route p o a j = e) ∨ e ∈ added p o a := by
  rcases mem_union.mp ((mem_support _).mp e.property) with h | h
  · obtain ⟨k, _, hk⟩ := mem_biUnion.mp h
    obtain ⟨i, _, hi⟩ := mem_image.mp hk
    exact .inl ⟨⟨k, i⟩, Subtype.ext (raw_inj hi)⟩
  exact .inr ((mem_added _).mpr h)

theorem added_marked (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K)
    (e : ↥(support p o a)) (h : e ∈ added p o a) :
    e.val.1 ∈ marks p o ∨ e.val.2 ∈ marks p o := by
  obtain ⟨v, hv, hm⟩ := mem_biUnion.mp ((mem_added _).mp h)
  obtain ⟨z, _, he⟩ := mem_image.mp hm
  rcases edge_order v (side (p z.1) z.2) with h | h
  · have h₁ : v = e.val.1.val := congrArg Prod.fst (h.symm.trans he)
    exact .inl ((mem_marks _).mpr (.inl (h₁ ▸ hv)))
  · have h₂ : v = e.val.2.val := congrArg Prod.snd (h.symm.trans he)
    exact .inr ((mem_marks _).mpr (.inl (h₂ ▸ hv)))

theorem edge_place (hp : Good p o a) (e : ↥(support p o a)) :
    edge (place p o e.val.1) (place p o e.val.2) = raw e.val := by
  have h := (support_lt hp _ e.property).le
  rw [edge, min_eq_left h, max_eq_right h]
  rfl

theorem added_image (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) :
    (added p o a).image (fun e => raw e.val) = extra p o a := by
  ext e
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact (mem_added _).mp hu
  · intro h
    have he : e ∈ edges p o a := mem_union_right _ h
    exact mem_image.mpr ⟨liftEdge e he, (mem_added _).mpr h, rfl⟩

theorem indicator_product (hp : Good p o a) (g : Graph n) :
    indicator g p o a =
      ∏ e ∈ added p o a, bit (g (edge (place p o e.val.1) (place p o e.val.2))) := by
  simp only [edge_place hp]
  rw [indicator, ← added_image, prod_image]
  exact fun _ _ _ _ h => Subtype.ext (raw_inj h)

theorem centered_step (η : Param ℓ) (hD : 0 < mean η) (x : Fin n → Label ℓ) {g : Graph n}
    (hg : Upper g) (s : Seg n L) (i : Fin s.1.val) :
    centered (fromGraph η g (fun v => (x v).1)) (s.2 i.castSucc) (s.2 i.succ) =
      bit (g (step s i)) -
      η.2 (x (step s i).1).1 * η.2 (x (step s i).2).1 / mean η / n := by
  let e := step s i
  let H := centered (fromGraph η g (fun v => (x v).1))
  have he : H (s.2 i.castSucc) (s.2 i.succ) = H e.1 e.2 := by
    rcases edge_order (s.2 i.castSucc) (s.2 i.succ) with h | h
    · change e = _ at h
      rw [h]
    · change e = _ at h
      rw [h]
      exact (centered_symm _).apply _ _
  have hrev : g (e.2, e.1) ≠ true := fun h => (step_lt s i).not_gt (hg _ _ h)
  change H _ _ = bit (g e) - η.2 (x e.1).1 * η.2 (x e.2).1 / mean η / n
  rw [he]
  simp only [H, centered, fromGraph, Matrix.of_apply, Prod.mk.eta, bit, hrev, Bool.false_eq_true, ite_false,
    add_zero, mul_div_cancel₀ _ hD.ne']
  ring

theorem weight_product (hp : Good p o a) (η : Param ℓ) (hD : 0 < mean η)
    (t : Fin K → ℝ) (x : Fin n → Label ℓ) {g : Graph n} (hg : Upper g) :
    (∏ k, weight η x g (t k) (p k)) =
      ∏ j : Traversal p, t j.1 *
        (bit (g (edge (place p o (route p o a j).val.1) (place p o (route p o a j).val.2))) -
        η.2 (x (place p o (route p o a j).val.1)).1 *
        η.2 (x (place p o (route p o a j).val.2)).1 / mean η / n) := by
  simp only [edge_place hp, raw_route]
  rw [Fintype.prod_sigma]
  refine prod_congr rfl fun k _ => ?_
  rw [weight, product, prod_mul_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ => centered_step η hD x hg (p k) i)

end GraphClustering.Path.Walk.Cost
end
