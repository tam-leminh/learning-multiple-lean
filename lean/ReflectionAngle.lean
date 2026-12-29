module

public import ReflectionPolar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! A comparison of independent half-normal variables at complementary variances. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


def wedge (a : ℝ) := {z : ℝ × ℝ | √(1-a) * z.2 < √a * z.1}

theorem wedge_meas (a : ℝ) : MeasurableSet (wedge a) :=
  measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)

theorem comparison (h0 : 0 ≤ a) (h1 : a ≤ 1) : Sector (wedge a) (arcsin √a) := by
  intro r hr u hu
  have hs : sin (arcsin √a) = √a :=
    sin_arcsin (by linarith [sqrt_nonneg a]) (sqrt_le_one.mpr h1)
  have hc : cos (arcsin √a) = √(1-a) := by rw [cos_arcsin,sq_sqrt h0]
  have hl := arcsin_nonneg.mpr (sqrt_nonneg a)
  have hh := arcsin_le_pi_div_two (√a)
  have he : 0 < sin (arcsin √a - u) ↔ u < arcsin √a := by
    refine ⟨fun hp => lt_of_not_ge fun hn => hp.not_ge
      (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hn) ?_),
      fun hp => sin_pos_of_pos_of_lt_pi (sub_pos.mpr hp) ?_⟩
    · linarith [hu.2,Real.pi_pos]
    · linarith [hu.1,Real.pi_pos]
  rw [sin_sub,hs,hc,sub_pos] at he
  change √(1-a) * (r * sin u) < √a * (r * cos u) ↔ _
  rw [mul_left_comm,mul_left_comm (√a),mul_lt_mul_iff_right₀ hr]
  exact he

theorem compare_normal (hs : s ≤ 1) :
    ((folded s).prod (folded (1-s))).real {z : ℝ × ℝ | z.2 < z.1} =
      (2/π) * arcsin √(s:ℝ) := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} := measurableSet_lt measurable_snd measurable_fst
  have hp (u : ℝ≥0) : Measurable (fun x : ℝ => √(u:ℝ)*x) := measurable_const.mul measurable_id
  have h := comparison s.coe_nonneg (by exact_mod_cast hs)
  rw [measureReal_def,← scale s,← scale (1-s),Measure.map_prod_map _ _ (hp s) (hp (1-s)),
    Measure.map_apply ((hp s).prodMap (hp (1-s))) hm,NNReal.coe_sub hs,NNReal.coe_one]
  exact sector_probability (wedge_meas _) h (arcsin_nonneg.mpr (sqrt_nonneg _))
    (arcsin_le_pi_div_two _)

end GraphClustering.Reflection
end
