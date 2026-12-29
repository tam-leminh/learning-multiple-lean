module

public import LocalMarginalEdges

/-! Decompose all degree constraints on a fixed core. On the support of
the graph law, the only random degrees left after fixing its internal
edges are sums of the outside stars. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree
open scoped Classical
namespace GraphClustering.LocalLaw

variable {n ℓ : ℕ} {V : Type} [Fintype V] [LinearOrder V] {E : Finset (V × V)}

theorem coord_range (E : Finset (V × V)) (f : V ↪ Fin n) (i : V)
    (e : Edge n) (he : e.1 < e.2) (hi : e.1 = f i ∨ e.2 = f i) :
    e ∈ Set.range (coord E f) := by
  have hc (a b : V) (h : (a,b) ∈ corePairs E) :
      sortEdge (f a) (f b) ∈ Set.range (coord E f) := by
    rcases mem_union.mp h with h|h
    · exact ⟨.inl ⟨(a,b),h⟩,rfl⟩
    · exact ⟨.inr (.inl ⟨(a,b),h⟩),rfl⟩
  have hall (w : Fin n) (hw : f i ≠ w) :
      sortEdge (f i) w ∈ Set.range (coord E f) := by
    rcases vertex_cases f w with ⟨v,rfl⟩|⟨j,rfl⟩
    · rcases core_all E i v (fun e => hw (congrArg f e)) with h|h
      · exact hc i v h
      · rw [sortEdge_swap]
        exact hc v i h
    · rw [sortEdge_swap]
      exact ⟨.inr (.inr (j,i)),rfl⟩
  have hs : sortEdge e.1 e.2 = e := by rw [sortEdge, min_eq_left he.le, max_eq_right he.le]
  suffices sortEdge e.1 e.2 ∈ Set.range (coord E f) from hs ▸ this
  rcases hi with hi|hi
  · exact hi.symm ▸ hall e.2 (hi ▸ he.ne)
  · rw [sortEdge_swap]
    exact hi.symm ▸ hall e.1 (hi ▸ he.ne')

def extraDegree (E : Finset (V × V)) (t : ↥(missing E) → Bool) (i : V) : ℕ :=
  ∑ e : ↥(missing E), if (i = e.val.1 ∨ i = e.val.2) ∧ t e = true then 1 else 0

def starCount (u : Out n V × V → Bool) (i : V) : ℕ :=
  ∑ j, if u (j,i) then 1 else 0

theorem degree_split (hE : Simple E) (f : V ↪ Fin n) {g : Graph n} (hg : Path.Upper g)
    (hp : ∀ e ∈ edges E f, g e = true) (i : V) :
    degree g (f i) = degreeIn E i +
      (extraDegree E (fun e => g (coreEdge f e)) i + starCount (fun p => g (starEdge f p)) i) := by
  let D (e : Edge n) := if (e.1 = f i ∨ e.2 = f i) ∧ g e = true then (1:ℕ) else 0
  have hoff (e : Edge n) (h : e ∉ Set.range (coord E f)) : D e = 0 := by
    unfold D
    split
    · rename_i h'
      exact (h (coord_range E f i e (hg _ _ h'.2) h'.1)).elim
    · rfl
  have hs : degree g (f i) = ∑ p, D (coord E f p) :=
    (Fintype.sum_of_injective (coord E f) (coord_inj hE f) _ D hoff (fun _ => rfl)).symm
  rw [hs, Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · rw [degreeIn, ← Finset.sum_attach E]
    apply sum_congr rfl
    intro e _
    have h : g (coreEdge f e) = true := hp _ (mem_image_of_mem _ e.property)
    simp only [D, coord, h, and_true]
    simp only [coreEdge, incident_sort, EmbeddingLike.apply_eq_iff_eq]
  · congr 1
    · refine sum_congr rfl fun e _ => ?_
      simp only [D, coord, coreEdge, incident_sort, EmbeddingLike.apply_eq_iff_eq]
      rfl
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      have hn := fun v => Ne.symm (outside_ne f j v)
      simp [D, coord, starEdge, incident_sort, hn, ite_and]
      rfl

def localEvent (E : Finset (V × V)) (d : V → ℕ) (y : Coords n E → Bool) : Prop :=
  (fun a : ↥E => y (.inl a)) = (fun _ => true) ∧
    ∀ i, extraDegree E (fun e => y (.inr (.inl e))) i +
      starCount (fun p => y (.inr (.inr p))) i = d i

theorem occurs_iff (hE : Simple E) (d : V → ℕ) (f : V ↪ Fin n) {g : Graph n}
    (hg : Path.Upper g) : occurs E d f g ↔ localEvent E d (g ∘ coord E f) := by
  have hiff : (∀ e ∈ edges E f, g e = true) ↔
      (fun a : ↥E => (g ∘ coord E f) (.inl a)) = (fun _ => true) := by
    constructor
    · intro hp
      exact funext fun a => hp _ (mem_image_of_mem _ a.property)
    · intro hp e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact congrFun hp ⟨a, ha⟩
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨hiff.mp hp, fun i => Nat.add_left_cancel ((degree_split hE f hg hp i).symm.trans (hd i))⟩
  · rintro ⟨hp,hd⟩
    exact ⟨hiff.mpr hp, fun i => (degree_split hE f hg (hiff.mpr hp) i).trans
      (congrArg (degreeIn E i + ·) (hd i))⟩

end GraphClustering.LocalLaw
end

