module

public import ShortSearchItems

/-! A fixed ordering resolves ties. Exponentiating preserves the order and
allows the empty list to have a lower value than every nonempty list. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open GraphClustering.Cycle MatrixSearch

variable {I Ω β : Type} {m l : ℕ} {L : ℕ → Finset I}
variable {F : I → Ω → ℝ} {V : ℕ → I → Ω → ℝ}

def select (F : I → Ω → ℝ) : List I → Ω → ℝ × Option I
  | [], _ => (0,none)
  | i :: s, y =>
    let t := select F s y
    if t.1 ≤ exp (F i y) then (exp (F i y),some i) else t

theorem value_measurable [MeasurableSpace Ω] (hF : ∀ i, Measurable (F i)) (s : List I) :
    Measurable (fun y => (select F s y).1) := by
  induction s with
  | nil => simp only [select]; exact measurable_const
  | cons i s ih =>
    simp only [select]
    have h := (hF i).exp
    simp only [apply_ite Prod.fst]
    exact Measurable.ite (measurableSet_le ih h) h ih

theorem report_measurable [MeasurableSpace Ω] [MeasurableSpace β]
    (hF : ∀ i, Measurable (F i)) (s : List I) (B : Option I → β) :
    Measurable (fun y => B (select F s y).2) := by
  induction s with
  | nil => simp only [select]; exact measurable_const
  | cons i s ih =>
    simp only [select, apply_ite Prod.snd, apply_ite B]
    exact Measurable.ite (measurableSet_le (value_measurable hF s) (hF i).exp)
      measurable_const ih

theorem dominates (F : I → Ω → ℝ) (s : List I) (y : Ω) (i : I) (hi : i ∈ s) :
    exp (F i y) ≤ (select F s y).1 := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    rw [select]
    dsimp only
    split
    next h =>
      rcases List.mem_cons.mp hi with rfl | hi
      · exact le_rfl
      exact (ih hi).trans h
    next h =>
      rcases List.mem_cons.mp hi with rfl | hi
      · exact le_of_not_ge h
      exact ih hi

theorem chosen (F : I → Ω → ℝ) (s : List I) (y : Ω) :
    select F s y = (0,none) ∨ ∃ i ∈ s, select F s y = (exp (F i y),some i) := by
  induction s with
  | nil => exact .inl rfl
  | cons i s ih =>
    rw [select]
    dsimp only
    split
    · exact .inr ⟨i,by simp,rfl⟩
    rcases ih with he | ⟨j,hj,he⟩
    · exact .inl he
    exact .inr ⟨j,List.mem_cons_of_mem _ hj,he⟩

def score (m : ℕ) (V : ℕ → I → Ω → ℝ) (i : ℕ × I) (y : Ω) :=
  V i.1 i.2 y - cycleTime m i.1 - searchPenalty i.1

def pick (m l : ℕ) (L : ℕ → Finset I) (V : ℕ → I → Ω → ℝ) (y : Ω) :=
  (select (score m V) (General.grid l L) y).2

theorem pick_measurable [MeasurableSpace Ω] [MeasurableSpace β] (m l : ℕ)
    (L : ℕ → Finset I) (hV : ∀ j i, Measurable (V j i)) (B : Option (ℕ × I) → β) :
    Measurable (fun y => B (pick m l L V y)) :=
  report_measurable (F := score m V)
    (fun i => ((hV i.1 i.2).sub measurable_const).sub measurable_const) (General.grid l L) B

theorem pick_empty (m l : ℕ) (L : ℕ → Finset I) (V : ℕ → I → Ω → ℝ)
    (h : ∀ j ∈ Icc 1 l, L j = ∅) (y : Ω) : pick m l L V y = none := by
  have he : General.grid l L = [] := by
    by_contra hne
    obtain ⟨⟨j,i⟩,hi⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hj,hg⟩ := General.mem_grid.mp hi
    rw [h _ hj] at hg
    exact notMem_empty _ hg
  rw [pick, he]
  rfl

theorem pick_wins (m l : ℕ) (L : ℕ → Finset I) (V : ℕ → I → Ω → ℝ)
    (h : Nonempty (Item l L)) (y : Ω) :
    ∃ i : Item l L, pick m l L V y = some i.val ∧
      ∀ j : Item l L, score m V j.val y ≤ score m V i.val y := by
  have hd (j : Item l L) := dominates (score m V) _ y j.val (List.mem_toFinset.mp j.property)
  rcases chosen (score m V) (General.grid l L) y with he | ⟨i,hi,he⟩
  · obtain ⟨j⟩ := h
    have hj := hd j
    rw [he] at hj
    exact ((exp_pos _).not_ge hj).elim
  refine ⟨⟨i,List.mem_toFinset.mpr hi⟩,congrArg Prod.snd he,fun j => exp_le_exp.mp ?_⟩
  exact (hd j).trans_eq (congrArg Prod.fst he)

end GraphClustering.ShortSearch
end
