module

public import SearchLimitUpper

/-! A measurable finite search with a fixed tie rule, a zero option and data-dependent
scores and reported targets. The lists themselves are deterministic. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Cycle GraphClustering.SearchLimit
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixSearch.General

variable {I Ω : Type} {m k J l : ℕ} {L : ℕ → Finset I}
variable {V T : ℕ → I → Ω → ℝ}
def select {A : Type} (value : A → Ω → ℝ × ℝ) : List A → Ω → ℝ × ℝ
  | [], _ => (0, 0)
  | a :: rest, y =>
    let w := select value rest y
    if w.1 ≤ (value a y).1 then value a y else w

theorem select_measurable [MeasurableSpace Ω] {A : Type} {value : A → Ω → ℝ × ℝ}
    (hm : ∀ i, Measurable (value i)) (s : List A) : Measurable (select value s) := by
  induction s with
  | nil => exact measurable_const
  | cons i s ih =>
    exact Measurable.ite (measurableSet_le ih.fst (hm i).fst) (hm i) ih

theorem select_dominates {A : Type} (value : A → Ω → ℝ × ℝ) (s : List A) (y : Ω) :
    ∀ i ∈ s, (value i y).1 ≤ (select value s y).1 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    intro i hi
    rw [select]
    dsimp only
    rcases List.mem_cons.mp hi with rfl | hi
    · split
      · exact le_rfl
      · exact le_of_not_ge (by assumption)
    · split
      next h => exact (ih i hi).trans h
      next => exact ih i hi

theorem select_chosen {A : Type} (value : A → Ω → ℝ × ℝ) (s : List A) (y : Ω) :
    select value s y = (0, 0) ∨ ∃ i ∈ s, select value s y = value i y := by
  induction s with
  | nil => exact Or.inl rfl
  | cons a s ih =>
    rw [select]
    dsimp only
    split
    · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
    · exact ih.imp_right fun ⟨i, hi, he⟩ => ⟨i, List.mem_cons_of_mem _ hi, he⟩

theorem select_nonneg {A : Type} (value : A → Ω → ℝ × ℝ) (s : List A) (y : Ω) :
    0 ≤ (select value s y).1 := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    rw [select]
    dsimp only
    split
    next h => exact ih.trans h
    next => exact ih

def grid (k : ℕ) (L : ℕ → Finset I) : List (ℕ × I) :=
  ((Icc 1 k).biUnion fun j => (L j).image (Prod.mk j)).toList

theorem mem_grid {j : ℕ} {g : I} :
    (j, g) ∈ grid k L ↔ j ∈ Icc 1 k ∧ g ∈ L j := by
  simp [grid]

def objective (m : ℕ) (V T : ℕ → I → Ω → ℝ) (a : ℕ × I) (y : Ω) : ℝ × ℝ :=
  (V a.1 a.2 y - cycleTime m a.1 - searchPenalty a.1, T a.1 a.2 y)

def answer (m k : ℕ) (L : ℕ → Finset I) (V T : ℕ → I → Ω → ℝ) (y : Ω) : ℝ :=
  (select (objective m V T) (grid k L) y).2

theorem measurable_answer [MeasurableSpace Ω] (m k : ℕ) (L : ℕ → Finset I)
    (hV : ∀ j g, Measurable (V j g)) (hT : ∀ j g, Measurable (T j g)) :
    Measurable (answer m k L V T) := by
  have h (a : ℕ × I) : Measurable (objective m V T a) :=
    (((hV a.1 a.2).sub measurable_const).sub measurable_const).prodMk (hT a.1 a.2)
  exact (select_measurable h _).snd

theorem winner (m k : ℕ) (L : ℕ → Finset I) (V T : ℕ → I → Ω → ℝ) (y : Ω) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∀ j ∈ Icc 1 k, ∀ g ∈ L j, V j g y - cycleTime m j - searchPenalty j ≤ r) ∧
      ((r = 0 ∧ answer m k L V T y = 0) ∨ ∃ j ∈ Icc 1 k, ∃ g ∈ L j,
        r = V j g y - cycleTime m j - searchPenalty j ∧ answer m k L V T y = T j g y) := by
  let f := objective m V T
  refine ⟨(select f (grid k L) y).1, select_nonneg _ _ _, ?_, ?_⟩
  · exact fun j hj g hg => select_dominates f (grid k L) y (j,g) (mem_grid.mpr ⟨hj,hg⟩)
  rcases select_chosen f (grid k L) y with hz | ⟨⟨j,g⟩,hmem,he⟩
  · exact Or.inl ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  exact Or.inr ⟨j, (mem_grid.mp hmem).1, g, (mem_grid.mp hmem).2,
    congrArg Prod.fst he, congrArg Prod.snd he⟩

def shells (L : ℕ → Finset I) (index : ℕ → I → ℕ) (j h : ℕ) : Finset I :=
  (L j).filter fun g => index j g = h

theorem bad_subset_early {Z : Type} (observe : Z → Ω) (V T : ℕ → I → Ω → ℝ)
    (L : ℕ → Finset I) (index : ℕ → I → ℕ) (best : ℕ → I) (t δ : ℝ)
    (hj : J ≤ k) (hbest : ∀ j ∈ Icc 1 J, best j ∈ L j)
    (hindex : ∀ j ∈ Icc 1 k, ∀ g ∈ L j, index j g ≤ j)
    (hbad : ∀ z, ∀ j ∈ Icc 1 k, ∀ g ∈ L j, δ < |T j g (observe z) - t| → index j g ≤ l) :
    observe ⁻¹' {y | δ < |answer m k L V T y - t|} ⊆
      earlyWinner m l J k (shells L index)
        (fun j g z => V j g (observe z)) (fun j z => V j (best j) (observe z)) := by
  intro z hz
  change δ < |answer m k L V T (observe z) - t| at hz
  obtain ⟨r, _, hw, hwin⟩ := winner m k L V T (observe z)
  refine ⟨r, ?_, ?_⟩
  · intro j hj'
    exact hw j (mem_Icc.mpr ⟨(mem_Icc.mp hj').1, (mem_Icc.mp hj').2.trans hj⟩)
      _ (hbest j hj')
  rcases hwin with hz' | ⟨j, hj', g, hg, he, ht⟩
  · exact Or.inl hz'.1
  rw [ht] at hz
  exact Or.inr ⟨j, hj', index j g, mem_range.mpr (Nat.lt_succ_of_le (hindex j hj' g hg)),
    hbad z j hj' g hg hz, g, mem_filter.mpr ⟨hg, rfl⟩, he⟩

end GraphClustering.MatrixSearch.General
end
