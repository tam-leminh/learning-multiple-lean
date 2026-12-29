module

public import ReplicatePair

/-! Deterministic conversion of loading and direction bounds into probe and score coefficients. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {e b ν d β : ℝ} {x : E n} {w : E p} {H : Op n}

theorem radial_bounds (hw : |‖Three.U w‖^2-1| ≤ d) (hd : d ≤ 1/2) :
    1/2 ≤ ‖Three.U w‖ ∧ ‖Three.U w‖ ≤ 2 ∧ w ≠ 0 := by
  have ht := norm_nonneg (Three.U w)
  rw [abs_le] at hw
  have hl : 1/2 ≤ ‖Three.U w‖ := by nlinarith
  refine ⟨hl,by nlinarith,?_⟩
  rintro rfl
  simp [Three.U] at hl
  linarith

theorem radial_regular (hH : WeightOK H) (hw : |‖Three.U w‖^2-1| ≤ d) (hd : d ≤ 1/2)
    (hl : b⁻¹ ≤ √ν/2) (hu : 2*√ν ≤ b)
    (hx : ‖x‖ + ‖H x‖ + ‖(H^2) x‖ + tr (H^4)/n ≤ b) :
    Regular b H (spike ν x w) := by
  obtain ⟨h1,h2,h3⟩ := radial_bounds hw hd
  refine ⟨hH,Angular.unit h3,?_,hx⟩
  change b⁻¹ ≤ √ν * ‖Three.U w‖ ∧ √ν * ‖Three.U w‖ ≤ b
  have hn := Real.sqrt_nonneg ν
  exact ⟨by nlinarith,by nlinarith⟩

theorem radial_rate (hν : 0 ≤ ν) (hw : |‖Three.U w‖^2-1| ≤ d) (hd : d ≤ 1/2)
    (hβ : |β| ≤ 2) (hx : |ν * ⟪x,H x⟫ - β| ≤ e) :
    |(spike ν x w).rate H - β| ≤ 2*e + 2*d := by
  have hh : |‖Three.U w‖^2| ≤ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith [(abs_le.mp hw).2]
  rw [spike_rate hν, show ν * ⟪x,H x⟫ * ‖Three.U w‖^2 - β =
    (ν * ⟪x,H x⟫ - β)*‖Three.U w‖^2 + β*(‖Three.U w‖^2-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,mul_comm (2:ℝ) e]
  exact add_le_add (mul_le_mul hx hh (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hβ hw (abs_nonneg _) (by norm_num))

theorem amp_lower {L : ℝ} (hb : 0 < b) (hL : 8*L ≤ b)
    (h1 : 1/2 ≤ ν*L) (hν : 0 < ν) (hu : ν ≤ 2) : b⁻¹ ≤ √ν/2 := by
  have he : ν ≤ 2*√ν := by
    have hg := Real.sq_sqrt hν.le
    have hf := Real.sqrt_nonneg ν
    nlinarith
  rw [inv_le_iff_one_le_mul₀ hb]
  nlinarith

theorem amp_upper (hb : 4 ≤ b) (hu : ν ≤ 2) : 2*√ν ≤ b := by
  have ht : √ν ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  linarith

theorem Side.mono {c : ℝ} (hs : Side n p b) (h : b ≤ c) : Side n p c :=
  ⟨hs.hn,hs.hp,hs.aspect.trans (mul_le_mul_of_nonneg_right h (by positivity)),
    hs.reverse.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩


end GraphClustering.Replicate
end
