module

public import TrialSearchBase

/-! The first accepted slot is a measurable selection and its level is minimal. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open Degree LocalLaw Inference

variable {ℓ n p k : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
    {B₁ B₂ C D c l b Λ K r B R r₀ c₂ : ℝ} {t : Params}

omit [NeZero ℓ] in
theorem mem_order (x : Slot ℓ n) : x ∈ order ℓ n := by
  exact List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,List.mem_map.mpr ⟨x.2,by simp,rfl⟩⟩

theorem sorted_order (ℓ n : ℕ) :
    (order ℓ n).Pairwise (fun a b => a.1 ≤ b.1) := by
  rw [order,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall fun _ _ => le_rfl
  have hs : (List.finRange (n+1)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hij.le
  refine hs.imp ?_
  intro i j hij x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact hij

omit [NeZero ℓ] in
theorem first_slot (f : Slot ℓ n → Prop) [DecidablePred f] (x : Slot ℓ n) (hx : f x) :
    ∃ j, ((order ℓ n).find? fun j => decide (f j)) = some j ∧ f j ∧ j.1 ≤ x.1 := by
  let g := fun j => decide (f j)
  have hm : ((order ℓ n).find? g).isSome := List.find?_isSome.mpr
    ⟨x,mem_order x,decide_eq_true hx⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨hj',a,b,he,ha⟩ := List.find?_eq_some_iff_append.mp hj
  refine ⟨j,hj,of_decide_eq_true hj',?_⟩
  have hd := mem_order x
  have hs := sorted_order ℓ n
  rw [he,List.mem_append] at hd
  rw [he,List.pairwise_append] at hs
  rcases hd with hd|hd
  · have hn := ha x hd
    simp [g,hx] at hn
  rcases List.mem_cons.mp hd with rfl|hm
  · exact le_rfl
  exact (List.pairwise_cons.mp hs.2.1).1 x hm

theorem measurable_find {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    (f : Ω → α → Prop) [∀ z, DecidablePred (f z)]
    (hf : ∀ j, MeasurableSet {z | f z j}) (g : Ω → Option α → β)
    (hg : ∀ j, Measurable (fun z => g z j)) (L : List α) :
    Measurable (fun z => g z (L.find? fun j => decide (f z j))) := by
  induction L with
  | nil => exact hg none
  | cons j L ih =>
    have h : Measurable (fun z => if f z j then g z (some j) else
        g z (L.find? fun i => decide (f z i))) := Measurable.ite (hf j) (hg (some j)) ih
    convert h using 1
    funext z
    by_cases hj : f z j <;> simp [hj]


theorem measurable_scan (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params)
    (g : Graph n) (J : Fin n → Fin ℓ) (colors : GraphApprox.Colors n B₂ k)
    (j : Slot ℓ n) :
    MeasurableSet {z : Extra ℓ n p | scan F B₁ B₂ K Λ r t g J colors z.1 z.2 j} := by
  have hc (U : Prop) : MeasurableSet {_z : Extra ℓ n p | U} := by
    by_cases h : U <;> simp [h]
  unfold scan
  simp only [Set.ofPred_and]
  apply MeasurableSet.inter (hc _)
  apply MeasurableSet.inter (hc _)
  apply MeasurableSet.inter (hc _)
  exact measurable_accepts measurable_const
    ((measurable_pi_apply j).comp measurable_snd.snd)
    (measurable_attenuated _ measurable_fst measurable_snd.fst) t r

theorem measurable_report {α : Type} [MeasurableSpace α]
    (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params) (f : Graph n → Option (Slot ℓ n) → α) :
    Measurable (fun y : View ℓ n p k B₂ => f y.1.1 (pick F B₁ B₂ K Λ r t y)) := by
  apply measurable_from_prod_countable_right
  intro v
  apply measurable_from_prod_countable_right
  intro w
  exact measurable_find (fun z : Extra ℓ n p => scan F B₁ B₂ K Λ r t v.1 v.2
    (Path.Color.bitDraws w) z.1 z.2)
    (measurable_scan F B₁ B₂ K Λ r t v.1 v.2 (Path.Color.bitDraws w))
    (fun _ j => f v.1 j) (fun _ => measurable_const) (order ℓ n)

theorem measurable_event (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params)
    (f : Graph n → Option (Slot ℓ n) → Prop) :
    MeasurableSet {y : View ℓ n p k B₂ | f y.1.1 (pick F B₁ B₂ K Λ r t y)} := by
  have h := measurable_report (p := p) (k := k) F B₁ B₂ K Λ r t
    (fun g : Graph n => fun j => decide (f g j))
  simpa only [decide_eq_true_eq] using measurableSet_eq_fun h (measurable_const (a := true))

theorem measurable_estimator (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params) :
    Measurable (Function.uncurry (estimator (n:=n) (p:=p) (k:=k) F B₁ B₂ K Λ r t)) := by
  exact (measurable_report F B₁ B₂ K Λ r t (report F)).comp (measurable_complete F)

end GraphClustering.TrialSearch
end
