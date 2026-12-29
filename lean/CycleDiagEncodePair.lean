module

public import CycleDiagEncodeBase

/-! Appendix P, Step 3. The smaller member of each nontrivial pair
stores the partner. Once that subset is specified there are only p
partner indices to record for the whole involution. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Cycle.Diag.Encoding

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M p r N : ℕ}

/-- A pairing including the r fixed mean runs. -/
structure Pairing (h : τ → τ) (p r : ℕ) : Prop where
  inv : Function.Involutive h
  fixed : (univ.filter fun a => h a = a).card = r
  moved : (univ.filter fun a => h a ≠ a).card = 2*p

theorem Pairing.card {h : τ → τ} (hh : Pairing h p r) :
    Fintype.card τ = 2*p + r := by
  have hc := card_filter_add_card_filter_not (s := univ) (fun a => h a = a)
  rw [hh.fixed, hh.moved, card_univ] at hc
  omega

/-- Any fixed ordering suffices. -/
def lower (h : τ → τ) : Finset τ :=
  univ.filter fun a => Fintype.equivFin τ a < Fintype.equivFin τ (h a)

omit [DecidableEq τ] in
theorem mem_lower {h : τ → τ} {a : τ} :
    a ∈ lower h ↔ Fintype.equivFin τ a < Fintype.equivFin τ (h a) := by
  simp only [lower, mem_filter, mem_univ, true_and]

theorem Pairing.lower_partner {h : τ → τ} (hh : Pairing h p r) {a : τ}
    (ha : a ∈ lower h) : h a ∉ lower h := by
  rw [mem_lower, hh.inv a]
  exact (mem_lower.mp ha).asymm

theorem Pairing.low_or_high {h : τ → τ} (hh : Pairing h p r) {a : τ}
    (ha : h a ≠ a) : a ∈ lower h ∨ h a ∈ lower h := by
  rw [mem_lower, mem_lower, hh.inv a]
  exact lt_or_gt_of_ne ((Fintype.equivFin τ).injective.ne ha.symm)

theorem Pairing.lower_card {h : τ → τ} (hh : Pairing h p r) : (lower h).card = p := by
  have hd : Disjoint (lower h) ((lower h).image h) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
    exact hh.lower_partner hb' ha
  have he : (univ.filter fun a => h a ≠ a) = lower h ∪ (lower h).image h := by
    ext a
    simp only [mem_filter, mem_union, mem_univ, true_and]
    constructor
    · intro ha
      exact (hh.low_or_high ha).imp_right fun h' => mem_image.mpr ⟨h a,h',hh.inv a⟩
    · rintro (ha|ha)
      · exact fun hfix => (mem_lower.mp ha).ne (congrArg _ hfix.symm)
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        rw [hh.inv b]
        exact fun hfix => (mem_lower.mp hb).ne (congrArg _ hfix)
  have hm := hh.moved
  rw [he, card_union_of_disjoint hd, card_image_of_injective _ hh.inv.injective] at hm
  omega

private theorem eq_on_moved {h g : τ → τ} (hh : Pairing h p r) (hg : Pairing g p r)
    (he : ∀ a ∈ lower h, h a = g a) (a : τ) (ha : h a ≠ a) : h a = g a := by
  rcases hh.low_or_high ha with hl|hl
  · exact he _ hl
  apply hg.inv.injective
  rw [hg.inv, ← he _ hl, hh.inv]

theorem Pairing.ext {h g : τ → τ} (hh : Pairing h p r) (hg : Pairing g p r)
    (hs : lower h = lower g) (he : ∀ a ∈ lower h, h a = g a) : h = g := by
  funext a
  by_cases ha : h a = a
  · by_cases hb : g a = a
    · exact ha.trans hb.symm
    · exact (eq_on_moved hg hh (fun b hb => (he b (hs.symm ▸ hb)).symm) a hb).symm
  · exact eq_on_moved hh hg he _ ha

theorem pairing_card (s : Finset (τ → τ)) (hs : ∀ h ∈ s, Pairing h p r) :
    s.card ≤ 2 ^ Fintype.card τ * Fintype.card τ ^ p := by
  rw [card_eq_sum_card_fiberwise
    (show Set.MapsTo lower (↑s : Set (τ → τ)) (↑(univ : Finset (Finset τ))) from
      fun _ _ => mem_univ _)]
  refine (sum_le_card_nsmul _ _ (Fintype.card τ ^ p) ?_).trans_eq ?_
  · intro t _
    by_cases hc : t.card = p
    · have he : Fintype.card (t → τ) = Fintype.card τ ^ p := by
        rw [Fintype.card_fun, Fintype.card_coe, hc]
      rw [← he, ← card_univ]
      refine card_le_card_of_injOn (fun h (a : t) => h a.val) (fun _ _ => mem_univ _) ?_
      intro h hh g hg heq
      obtain ⟨hh,hht⟩ := mem_filter.mp hh
      obtain ⟨hg,hgt⟩ := mem_filter.mp hg
      refine (hs h hh).ext (hs g hg) (hht.trans hgt.symm) fun a ha => ?_
      exact congrFun heq ⟨a,hht ▸ ha⟩
    · have hempty : (s.filter fun h => lower h = t) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro h hh
        obtain ⟨hh',rfl⟩ := mem_filter.mp hh
        exact hc (hs h hh').lower_card
      simp [hempty]
  · rw [card_univ, Fintype.card_finset, smul_eq_mul]

end GraphClustering.Cycle.Diag.Encoding
end
