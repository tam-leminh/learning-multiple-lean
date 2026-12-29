module

public import ShortSearchBound
public import GraphRule

/-! The same entry determines the selected normalized profile and clipped
covariance estimate. The procedure uses no unknown population parameters. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open Degree LocalLaw Inference CandidateNet Replicate GraphInputs GraphSearch

variable {ℓ m n p : ℕ} [NeZero ℓ] [NeZero m] {F : Classes ℓ}
variable {P : Population ℓ} {B₁ B₂ C D K r b : ℝ} {g : Cube.Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}

def clip (x : ℝ) := max (-1) (min 1 x)

theorem clip_le (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_error (x y : ℝ) (hy : |y| ≤ 1) : |clip x - y| ≤ |x - y| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rw [clip,abs_le]
  constructor
  · rcases le_total (1:ℝ) x with hx | hx
    · have hm := le_max_right (-1:ℝ) (min 1 x)
      rw [min_eq_left hx] at hm ⊢
      linarith [abs_nonneg (x-y)]
    rw [min_eq_right hx]
    linarith [le_max_right (-1:ℝ) x, neg_le_abs (x-y)]
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [abs_nonneg (x-y)]) ((min_le_right _ _).trans
    (by linarith [le_abs_self (x-y)]))

omit [NeZero ℓ] in
theorem covariance_le (P : Population ℓ) : |P.covariance| ≤ 1 := by
  have hm (j) : (∫ t, t ∂P.b j) ∈ Set.Icc (0:ℝ) 2 := by
    have hi : Integrable (fun t : ℝ => t) (P.b j) := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable 2 ?_
      filter_upwards [P.support j] with t ht
      simpa only [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
    refine ⟨integral_nonneg_of_ae ((P.support j).mono fun _ ht => ht.1),?_⟩
    simpa using integral_mono_ae hi (integrable_const (μ := P.b j) (2:ℝ))
      ((P.support j).mono fun _ ht => ht.2)
  have hp (j) := mul_nonneg (P.positive j).le (P.propensity j).le
  have hu := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hm j).2 (hp j)
  rw [← sum_mul, P.mean_a] at hu
  rw [Population.covariance, abs_le]
  have hl := sum_nonneg (s := univ) fun j _ => mul_nonneg (hp j) (hm j).1
  constructor <;> linarith

def winner (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (a : Info) (y : Obs m n p ℓ) :=
  pick m (stop (Cube.dimension ℓ g) n) (entries S B₂ g a y.1) (value F B₂ y.1) y.2

def profile (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (a : Info) (y : Obs m n p ℓ) : Path.Space :=
  (winner S B₂ g a y).elim 0 fun i => GraphInputs.image (fitFirst F y.1) i.2

def estimate (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (a : Info) (y : Obs m n p ℓ) :=
  clip ((winner S B₂ g a y).elim 0 fun i => Degree.covariance (fitFirst F y.1) i.2)

def distance (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (P : Population ℓ) (y : Obs m n p ℓ) :=
  ‖profile S B₂ g (supplied g P) y - GraphInputs.image P.η P.triple‖

theorem empty_output (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (a : Info) (y : Obs m n p ℓ)
    (hempty : ∀ j ∈ Icc 1 (stop (Cube.dimension ℓ g) n), entries S B₂ g a y.1 j = ∅) :
    profile S B₂ g a y = 0 ∧ estimate S B₂ g a y = 0 := by
  have he : winner S B₂ g a y = none := pick_empty _ _ _ _ hempty _
  norm_num [profile,estimate,he,clip]

theorem measurable_report {β : Type} [MeasurableSpace β]
    (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (a : Info)
    (report : Context m n ℓ → Option (ℕ × Triple ℓ) → β) :
    Measurable (fun y : Obs m n p ℓ => report y.1 (winner S B₂ g a y)) := by
  apply measurable_from_prod_countable_right
  intro x
  exact pick_measurable (Ω := ArrayData m n p) m (stop (Cube.dimension ℓ g) n)
    (entries S B₂ g a x) (V := value F B₂ x) (fun _ _ => Replicate.mscore _ _) (report x)

theorem measurable_profile (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (a : Info) :
    @Measurable (Obs m n p ℓ) Path.Space _ (borel Path.Space) (profile S B₂ g a) := by
  let _ := borel Path.Space
  exact measurable_report S B₂ g a (fun x t =>
    t.elim 0 fun i => GraphInputs.image (fitFirst F x) i.2)

theorem measurable_estimate (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (a : Info) :
    Measurable (estimate (m := m) (n := n) (p := p) S B₂ g a) :=
  measurable_report S B₂ g a (fun x t =>
    clip (t.elim 0 fun i => Degree.covariance (fitFirst F x) i.2))

theorem measurable_distance (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (P : Population ℓ) :
    Measurable (distance (m := m) (n := n) (p := p) S B₂ g P) :=
  measurable_report S B₂ g (supplied g P) fun x t =>
    ‖(t.elim 0 fun i => GraphInputs.image (fitFirst F x) i.2) - GraphInputs.image P.η P.triple‖

def deviation (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (P : Population ℓ) (r : ℝ) :
    Set (Obs m n p ℓ) := {y | r < distance S B₂ g P y}

def inaccurate (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (P : Population ℓ) (D : ℝ) :
    Set (Obs m n p ℓ) :=
  {y | D * (distance S B₂ g P y + noise n) <
    |estimate S B₂ g (supplied g P) y - P.covariance|}

theorem measurable_deviation (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (P : Population ℓ) (r : ℝ) :
    MeasurableSet (deviation (m := m) (n := n) (p := p) S B₂ g P r) :=
  measurableSet_lt measurable_const (measurable_distance S B₂ g P)

theorem measurable_inaccurate (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (P : Population ℓ) (D : ℝ) :
    MeasurableSet (inaccurate (m := m) (n := n) (p := p) S B₂ g P D) :=
  measurableSet_lt (measurable_const.mul ((measurable_distance S B₂ g P).add measurable_const))
    (continuous_abs.measurable.comp ((measurable_estimate S B₂ g _).sub measurable_const))

end GraphClustering.ShortSearch
end
