module

public import Population

/-! The population classes in the paper, parametrized by mixture masses and rates. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Inference


variable {ℓ : ℕ} {P : Population ℓ}


/-- The rate of propensity type i is D times its propensity. No regularity of the
two endpoints as functions of the degree parameters is assumed. -/
structure Classes (ℓ : ℕ) where
  size : 2 ≤ ℓ
  support : Set (Param ℓ)
  nonempty : support.Nonempty
  compact : IsCompact support
  lower : Param ℓ → ℝ
  upper : Param ℓ → ℝ
  δ : ℝ
  R : ℝ
  weak : ℝ
  strong : ℝ
  limit : ℝ
  positive : 0 < δ
  box : ∀ E ∈ support, InBox δ R E
  weak_pos : 0 < weak
  strong_lt : strong < 1
  limit_lt : limit < 1
  start : ∀ E ∈ support, weak ≤ lower E
  width : ∀ E ∈ support, lower E < upper E
  stop : ∀ E ∈ support, upper E ≤ strong
  subcritical : ∀ E ∈ support, cg E * upper E ^ 2 ≤ limit

def Classes.atLevel (C : Classes ℓ) (l : ℝ) : Set (Population ℓ) :=
  {Q | Q.η ∈ C.support ∧ |Q.τ| ∈ Set.Icc (C.lower Q.η) (C.upper Q.η) ∧
    Q.ν ^ 2 * Q.Phi = l}

theorem Classes.graph_bound (C : Classes ℓ) {E : Param ℓ} (hE : E ∈ C.support)
    {t : ℝ} (ht : |t| ≤ C.upper E) : cg E * t^2 ≤ C.limit := by
  let _ : NeZero ℓ := ⟨by have := C.size; omega⟩
  refine le_trans ?_ (C.subcritical _ hE)
  apply mul_le_mul_of_nonneg_left _ (cg_pos C.positive (C.box E hE)).le
  simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2

theorem Classes.boundary (C : Classes ℓ) (hq : P ∈ C.atLevel 1) : P.AtBoundary := by
  refine ⟨?_,hq.2.2⟩
  rw [← P.graph_level]
  exact (C.graph_bound hq.1 hq.2.1.2).trans_lt C.limit_lt

/-- Every allowed mixture can be used as the centre of a local construction.
The nuisance law and the feature strength here only initialize the construction. -/
theorem Classes.interior (C : Classes ℓ) {E : Param ℓ} (hE : E ∈ C.support) :
    ∃ P : Population ℓ, P.η = E ∧ C.lower E < |P.τ| ∧ |P.τ| < C.upper E ∧ P.B < 1 := by
  let _ : NeZero ℓ := ⟨by have := C.size; omega⟩
  have hbox := C.box E hE
  have hm := mean_pos C.positive hbox
  obtain ⟨t,hlo,hhi⟩ := exists_between (C.width E hE)
  have ht := ((C.weak_pos.trans_le (C.start E hE)).trans hlo)
  have ht' := hhi.trans_le (C.stop E hE)
  let Q : Population ℓ :=
    { π := E.1
      a := fun i => E.2 i / mean E
      b := fun _ => Measure.dirac 1
      D := mean E
      τ := t
      ν := 1
      positive := fun i => C.positive.trans_le (hbox.weight i)
      total := hbox.total
      propensity := fun i => div_pos (C.positive.trans_le (hbox.rate i)) hm
      ordered := fun i j hij => (div_lt_div_iff_of_pos_right hm).mpr
        ((lt_add_of_pos_right _ C.positive).trans_le (hbox.gap i j hij))
      prob := fun _ => inferInstance
      support := fun _ => by simp
      mean_a := by
        simp_rw [← mul_div_assoc]
        rw [← sum_div]
        exact div_self hm.ne'
      mean_b := by simp [hbox.total]
      degree_pos := hm
      interaction := (abs_of_pos ht).trans_lt (ht'.trans C.strong_lt)
      strength := zero_lt_one }
  have hq : Q.η = E := by
    refine Prod.ext rfl (funext fun i => ?_)
    change mean E * (E.2 i / mean E) = E.2 i
    field_simp
  refine ⟨Q,hq,hlo.trans_eq (abs_of_pos ht).symm,?_,?_⟩
  · exact (abs_of_pos ht).trans_lt hhi
  · rw [← Q.graph_level,hq]
    exact (C.graph_bound hE ((abs_of_pos ht).trans_lt hhi).le).trans_lt C.limit_lt

end GraphClustering.Inference
end
