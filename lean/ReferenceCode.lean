module

public import ReferenceEdge

/-! Recovering the graph and the edge order from a word of vertices. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}


def readEdge (w : Word n m) (i : Fin m) : Edge n :=
  (min (w (i,true)) (w (i,false)),max (w (i,true)) (w (i,false)))

def readBit (w : Word n m) (i : Fin m) := decide (w (i,true) < w (i,false))

theorem read_word (hg : Path.Upper g) (c : Code g m) (i : Fin m) :
    readEdge (word c) i = (c.1 i).1 ∧ readBit (word c) i = c.2 i := by
  have hh := upper_edge hg (c.1 i)
  cases h : c.2 i <;> simp [readEdge,readBit,word,vertex,h,min_eq_left hh.le,
    max_eq_right hh.le,min_eq_right hh.le,max_eq_left hh.le,hh,hh.not_gt]

theorem word_injective (hg : Path.Upper g) :
    Function.Injective (word (g := g) (m := m)) := by
  intro a b h
  refine Prod.ext (Equiv.ext fun i => Subtype.ext ?_) (funext fun i => ?_)
  · exact (read_word hg a i).1.symm.trans (h ▸ (read_word hg b i).1)
  · exact (read_word hg a i).2.symm.trans (h ▸ (read_word hg b i).2)

theorem shows_iff {w : Word n m} (h : Shows w g) (e : Edge n) :
    g e = true ↔ ∃ i, readEdge w i = e := by
  obtain ⟨hg,c,rfl⟩ := h
  constructor
  · intro he
    refine ⟨c.1.symm ⟨e,he⟩,?_⟩
    rw [(read_word hg c _).1,c.1.apply_symm_apply]
  · rintro ⟨i,rfl⟩
    rw [(read_word hg c i).1]
    exact (c.1 i).2

theorem shows_unique {w : Word n m} (h : Shows w g) (h' : Shows w g') : g = g' := by
  ext e
  exact Bool.eq_iff_iff.mpr ((shows_iff h e).trans (shows_iff h' e).symm)

theorem shows_count {w : Word n m} (h : Shows w g) : count g = m := by
  obtain ⟨_,c,_⟩ := h
  exact (Fintype.card_congr c.1).symm.trans (Fintype.card_fin m)

theorem shows_hist {w : Word n m} (h : Shows w g) : hist w = degree g := by
  obtain ⟨hg,c,rfl⟩ := h
  exact hist_word hg c

theorem word_count (hg : Path.Upper g) (hm : count g = m) :
    Fintype.card {w : Word n m // Shows w g} = m.factorial * 2^m := by
  let f : Code g m → {w : Word n m // Shows w g} := fun c => ⟨word c,hg,c,rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => word_injective hg (congrArg Subtype.val h),?_⟩
    rintro ⟨w,_,c,rfl⟩
    exact ⟨c,rfl⟩
  let e : Fin m ≃ Present g := Fintype.equivOfCardEq ((Fintype.card_fin m).trans hm.symm)
  rw [← Fintype.card_congr (Equiv.ofBijective f hf)]
  simp [Code,Fintype.card_equiv e]

def project (d : Fin n → ℕ) (z : Stub d) := z.1

theorem hist_project (d : Fin n → ℕ) : hist (project d) = d := by
  ext i
  let f := fun j : Fin n => if i = j then (1:ℝ) else 0
  have hu := (hist_add (project d) f).symm.trans (sum_stub d f)
  simpa [f] using hu

end GraphClustering.Reference
end
