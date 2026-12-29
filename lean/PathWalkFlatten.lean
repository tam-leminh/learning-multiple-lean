module

public import PathWalkBase

/-! A product of walk terms at the same deleted vertex is one walk
term on the flattened family. Repeated extra edge indicators contribute
only one copy because they take values zero and one. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {k j K n L : ℕ}

def row (p : Fin (k*j) → Seg n L) (r : Fin k) : Fin j → Seg n L :=
  fun v => p (finProdFinEquiv (r,v))

def joinMask (a : Fin k → Mask j) : Mask (k*j) :=
  univ.biUnion fun r =>
    (a r).image fun z => (finProdFinEquiv (r,z.1),z.2)

theorem ends_row (p : Fin (k*j) → Seg n L) (r : Fin k) :
    ends (row p r) ⊆ ends p := by
  intro i hi
  obtain ⟨⟨v,b⟩,_,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨(finProdFinEquiv (r,v),b),mem_univ _,rfl⟩

theorem extra_joinMask (p : Fin (k*j) → Seg n L) (o : Option (Fin n))
    (a : Fin k → Mask j) (e : Edge n) :
    e ∈ extra p o (joinMask a) ↔ ∃ r, e ∈ extra (row p r) o (a r) := by
  constructor
  · intro he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨r,_,hz⟩ := mem_biUnion.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact ⟨r,mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨v,hv,rfl⟩⟩⟩
  · rintro ⟨r,he⟩
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨(finProdFinEquiv (r,z.1),z.2),
      mem_biUnion.mpr ⟨r,mem_univ _,mem_image.mpr ⟨z,hz,rfl⟩⟩,rfl⟩⟩

theorem edges_row (p : Fin (k*j) → Seg n L) (o : Option (Fin n))
    (a : Fin k → Mask j) (r : Fin k) :
    edges (row p r) o (a r) ⊆ edges p o (joinMask a) := by
  intro e he
  rcases mem_union.mp he with he|he
  · obtain ⟨v,_,hv⟩ := mem_biUnion.mp he
    exact mem_union_left _ (mem_biUnion.mpr ⟨finProdFinEquiv (r,v),mem_univ _,hv⟩)
  · exact mem_union_right _ ((extra_joinMask p o a e).mpr ⟨r,he⟩)

theorem verts_rows (p : Fin (k*j) → Seg n L) (i v : Fin n)
    (hv : v ∈ verts p (some i)) :
    v = i ∨ ∃ r, v ∈ verts (row p r) (some i) := by
  rcases mem_union.mp hv with hv|hv
  · left
    simpa using hv
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hv
  obtain ⟨⟨r,z⟩,rfl⟩ := finProdFinEquiv.surjective w
  exact Or.inr ⟨r,mem_union_right _ (mem_biUnion.mpr ⟨z,mem_univ _,hw⟩)⟩

theorem good_rows {p : Fin (k*j) → Seg n L} {i : Fin n} {a : Fin k → Mask j}
    (h : ∀ r, Good (row p r) (some i) (a r)) : Good p (some i) (joinMask a) := by
  constructor
  · intro P hP
    have hroot (v : Fin n) (hv : v ∈ verts p (some i)) : P v ↔ P i := by
      rcases verts_rows p i v hv with rfl | ⟨r,hr⟩
      · rfl
      exact (h r).1 P (fun e he => hP e (edges_row p _ a r he)) v hr i
        (mem_union_left _ (by simp))
    exact fun v hv w hw => (hroot v hv).trans (hroot w hw).symm
  · intro e he
    obtain ⟨r,hr⟩ := (extra_joinMask p _ a e).mp he
    exact (h r).2 e hr

private theorem indicator_one (g : Graph n) (p : Fin K → Seg n L)
    (o : Option (Fin n)) (a : Mask K) (h : ∀ e ∈ extra p o a, g e = true) :
    indicator g p o a = 1 :=
  prod_eq_one (fun e he => by simp [Path.bit,h e he])

private theorem indicator_zero (g : Graph n) (p : Fin K → Seg n L)
    (o : Option (Fin n)) (a : Mask K) {e : Edge n} (he : e ∈ extra p o a)
    (hg : g e ≠ true) : indicator g p o a = 0 :=
  prod_eq_zero he (by simp [Path.bit,hg])

theorem indicator_rows (g : Graph n) (p : Fin (k*j) → Seg n L) (i : Fin n)
    (a : Fin k → Mask j) :
    indicator g p (some i) (joinMask a) = ∏ r, indicator g (row p r) (some i) (a r) := by
  by_cases h : ∀ e ∈ extra p (some i) (joinMask a), g e = true
  · rw [indicator_one _ _ _ _ h]
    exact (prod_eq_one fun r _ => indicator_one _ _ _ _ fun e he =>
      h e ((extra_joinMask p _ a e).mpr ⟨r,he⟩)).symm
  · obtain ⟨e,he⟩ := not_forall.mp h
    obtain ⟨he,hg⟩ := not_imp.mp he
    obtain ⟨r,hr⟩ := (extra_joinMask p _ a e).mp he
    rw [indicator_zero g p _ _ he hg]
    exact (prod_eq_zero (mem_univ r) (indicator_zero g (row p r) _ _ hr hg)).symm

end GraphClustering.Path.Walk
end

