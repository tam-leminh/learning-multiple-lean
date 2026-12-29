module

public import SpikeWeight

/-! An observable direction attaining the squared operator norm to additive 1/n. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Spike

variable {n p : ℕ}

abbrev UnitVectors (p : ℕ) := {x : E p // ‖x‖ = 1}

def firstUnit (hp : 0 < p) : UnitVectors p :=
  ⟨EuclideanSpace.basisFun (Fin p) ℝ ⟨0,hp⟩,
    (EuclideanSpace.basisFun (Fin p) ℝ).orthonormal.norm_eq_one _⟩

def unitSequence (hp : 0 < p) : ℕ → UnitVectors p :=
  let _ : Nonempty (UnitVectors p) := ⟨firstUnit hp⟩
  TopologicalSpace.denseSeq (UnitVectors p)

theorem unitSequence_dense (hp : 0 < p) : DenseRange (unitSequence hp) := by
  let _ : Nonempty (UnitVectors p) := ⟨firstUnit hp⟩
  exact TopologicalSpace.denseRange_denseSeq _

theorem exists_near_unit (hp : 0 < p) (T : Rect n p) :
    ∃ k : ℕ, ‖T‖^2 - 1/((max n 1:ℕ):ℝ) < ‖T (unitSequence hp k).val‖^2 := by
  let u := ‖T‖^2 - 1/((max n 1:ℕ):ℝ)
  by_contra! h
  have h₀ : 0 ≤ u := (sq_nonneg _).trans (h 0)
  have he : ‖T‖ ≤ √u := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (sqrt_nonneg _) ?_
    intro x hx
    refine Real.le_sqrt_of_sq_le ?_
    exact (unitSequence_dense hp).induction_on (p := fun v => ‖T v.val‖^2 ≤ u) ⟨x,hx⟩
      (isClosed_le ((T.continuous.comp continuous_subtypeVal).norm.pow 2) continuous_const) h
  have hu := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [sq_sqrt h₀] at hu
  exact (sub_lt_self _ (by positivity : 0 < 1/((max n 1:ℕ):ℝ))).not_ge hu

/-- The index is the first point of the dense sequence meeting the
tolerance. The max in the denominator also defines the rule at n = 0. -/
def nearIndex (hp : 0 < p) (T : Rect n p) : ℕ := Nat.find (exists_near_unit hp T)

theorem nearIndex_measurable (hp : 0 < p) :
    Measurable (nearIndex (n := n) hp) := by
  refine measurable_find (exists_near_unit hp) ?_
  intro k
  exact measurableSet_lt (by fun_prop) (by fun_prop)

/-- A measurable approximate top right singular direction, using only
the weight and the observation. -/
def direction (s : ℝ) (K : Op n) (Y : Rect n p) : E p :=
  if hp : 0 < p then
    (unitSequence hp (nearIndex hp ((positive K).weighted s Y))).val
  else 0

theorem direction_measurable (s : ℝ) (K : Op n) :
    Measurable (direction (p := p) s K) := by
  unfold direction
  by_cases hp : 0 < p
  · have hc : Continuous (fun Y : Rect n p => (positive K).weighted s Y) := by
      unfold Spectrum.weighted
      fun_prop
    have hm := (nearIndex_measurable hp).comp hc.measurable
    simp only [dite_eq_left hp]
    exact (measurable_of_countable (fun k => (unitSequence hp k).val)).comp hm
  simp only [dite_eq_right hp]
  exact measurable_const

theorem direction_unit (s : ℝ) (K : Op n) (Y : Rect n p) (hp : 0 < p) :
    ‖direction s K Y‖ = 1 := by
  rw [direction,dite_eq_left hp]
  exact (unitSequence hp _).property

theorem direction_max (s : ℝ) (K : Op n) (Y : Rect n p) (hn : 0 < n) (hp : 0 < p) :
    ‖(positive K).weighted s Y‖^2 - 1/(n:ℝ) ≤
      ‖(positive K).weighted s Y (direction s K Y)‖^2 := by
  rw [direction,dite_eq_left hp,nearIndex]
  have h := Nat.find_spec (exists_near_unit hp ((positive K).weighted s Y))
  simpa only [max_eq_left (show 1 ≤ n from hn)] using h.le

end GraphClustering.Spike
end
