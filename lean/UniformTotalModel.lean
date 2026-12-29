module

public import GraphRule

/-! Domain of the finite network experiment. The chance of success is a
probability whenever the edge parameters lie in the unit interval. This
condition holds uniformly throughout the class at large sample sizes. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace GraphClustering.UniformTotal

open Inference LocalLaw Degree PairTest
variable {n p m ℓ : ℕ} {F : Classes ℓ} {l : ℝ}

def Valid (P : Population ℓ) (n : ℕ) : Prop :=
  ∀ (x : Fin n → Label ℓ) (e : Edge n), edgeRate P.η P.τ x e ∈ Set.Icc (0:ℝ) 1

theorem valid_one (P : Population ℓ) : Valid P 1 := by
  intro x e
  rw [edgeRate,ite_eq_right (not_lt.mpr (le_of_eq (Subsingleton.elim e.2 e.1)))]
  exact ⟨le_rfl,zero_le_one⟩

theorem valid_size (P : Population ℓ) (hP : P ∈ F.atLevel l)
    (hn : 2*F.R^2/F.δ ≤ n) : Valid P n := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  intro x e
  have h := rate_bounds F.positive (F.box _ hP.1) P.interaction.le x e
  exact ⟨h.1,h.2.trans (div_le_one_of_le₀ hn (Nat.cast_nonneg _))⟩

theorem eventually_valid (F : Classes ℓ) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : ℝ) (P : Population ℓ), P ∈ F.atLevel l → Valid P n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*F.R^2/F.δ))] with n h l P hP
  exact valid_size P hP h

theorem observed_probability (P : Population ℓ) (hP : P ∈ F.atLevel l) (h : Valid P n)
    (m p : ℕ) : IsProbabilityMeasure (GraphSample.law P m n p) := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  have hv : IsProbabilityMeasure (vertexLaw n P.η P.τ P.b) :=
    vertexLaw_valid F.positive (F.box P.η hP.1) P.interaction.le (fun x e => (h x e).2)
  have : IsProbabilityMeasure (Likelihood.drawLaw P n p) := by
    unfold Likelihood.drawLaw Empirical.law
    infer_instance
  exact GraphSample.graph_prob P m n p

theorem experiment_probability (P : Population ℓ) (hP : P ∈ F.atLevel l) (h : Valid P n)
    (e : Estimator (GraphSample.Data m n p)) :
    IsProbabilityMeasure (GraphSample.law P m n p ⊗ₘ e.random) := by
  have := observed_probability P hP h m p
  infer_instance

/-- The observation and seed law is normalized at each valid size,
and eventually for all levels and populations in the class at once. -/
structure ProbabilityLaws (F : Classes ℓ) (f : GraphSample.Rule m) : Prop where
  valid : ∀ (n p : ℕ) (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l → Valid P n →
    ∀ i, IsProbabilityMeasure (GraphSample.law P m n p ⊗ₘ (f i n p).random)
  large : ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l →
    Valid P n ∧ ∀ i, IsProbabilityMeasure (GraphSample.law P m n p ⊗ₘ (f i n p).random)

theorem probability_laws (F : Classes ℓ) (f : GraphSample.Rule m) : ProbabilityLaws F f := by
  refine ⟨fun n p P l hp hv i => experiment_probability P hp hv (f i n p),?_⟩
  filter_upwards [eventually_valid F] with n h p P l hp
  exact ⟨h l P hp,fun i => experiment_probability P hp (h l P hp) (f i n p)⟩

end GraphClustering.UniformTotal
end
