module

public import CubeSolve
public import CubeLoading

/-! Smoothness and validity in a neighbourhood of the origin. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {x : Point i j g}

theorem smooth_delta (k : Fin 3) : ContDiffAt ℝ ∞ (fun y : Point i j g => delta y k) x := by
  by_cases h : k ∈ univ.filter (fun a => g a = false)
  · simp only [delta, dite_eq_left h]
    fun_prop
  · simp only [delta, dite_eq_right h]
    fun_prop

theorem smooth_move (b : Bool) :
    ContDiffAt ℝ ∞ (fun y : Point i j g => move y b) x := by
  apply contDiffAt_pi.mpr
  intro k
  by_cases h : k ∈ middle i j
  · simp only [move, dite_eq_left h]
    fun_prop
  · simp only [move, dite_eq_right h]
    fun_prop

variable (P : Population ℓ)

theorem smooth_base (b : Bool) : ContDiffAt ℝ ∞ (fun y => base P y b) x := by
  have hm := smooth_move (x := x) b
  have ht : ContDiffAt ℝ ∞ (fun y => if b then delta y 2 else 0) x := by
    cases b
    · exact contDiffAt_const
    · exact smooth_delta 2
  unfold base expect
  fun_prop

theorem smooth_q : ContDiffAt ℝ ∞ (q P) x := by
  have hm := smooth_base (x := x) P false
  unfold q tilted
  simp only [div_eq_mul_inv]
  fun_prop

theorem smooth_interaction : ContDiffAt ℝ ∞ (interaction P) x :=
  contDiffAt_const.add (smooth_delta 0)

theorem smooth_level : ContDiffAt ℝ ∞ (level P) x :=
  contDiffAt_const.add (smooth_delta 1)

theorem smooth_factor (hs : cg P.η * interaction P x ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun y => factor P (interaction P y)) x := by
  have ht := smooth_interaction (x := x) P
  exact ContDiffAt.div (contDiffAt_const.mul (ht.pow 2))
    (contDiffAt_const.sub (contDiffAt_const.mul (ht.pow 2))) (sub_pos.mpr hs).ne'

theorem smooth_slope : ContDiffAt ℝ ∞ (slope P) x :=
  contDiffAt_const.mul (smooth_gram P.η (sizeMass P.η) (smooth_base P true) contDiffAt_const)

theorem smooth_target (hl : 0 < level P x) (hs : cg P.η * interaction P x ^ 2 < 1)
    (hf : 0 < factor P (interaction P x)) :
    ContDiffAt ℝ ∞ (target P) x :=
  ContDiffAt.div ((((smooth_level P).pow 2).inv (pow_ne_zero 2 hl.ne')).sub
    (smooth_gram P.η (mass P.η) (smooth_q P) (smooth_q P)))
    (smooth_factor P hs) hf.ne'

theorem smooth_gap (hl : 0 < level P x) (hs : cg P.η * interaction P x ^ 2 < 1)
    (hf : 0 < factor P (interaction P x)) (ht : 0 < target P x) :
    ContDiffAt ℝ ∞ (gap P) x :=
  (smooth_gram P.η (sizeMass P.η) (smooth_base P true) (smooth_base P true)).sub
    ((smooth_target P hl hs hf).sqrt ht.ne')

structure Regular (P : Population ℓ) (x : Point i j g) : Prop where
  level_pos : 0 < level P x
  subcrit : cg P.η * interaction P x ^ 2 < 1
  factor_pos : 0 < factor P (interaction P x)
  target_pos : 0 < target P x
  slope_neg : slope P x < 0
  disc : 0 < slope P x ^ 2 - 4 * quad P i j * gap P x

theorem smooth_triple (h : Regular P x) : ContDiffAt ℝ ∞ (triple P) x := by
  have ha : ContDiffAt ℝ ∞ (adjustment P) x :=
    smooth_root contDiffAt_const (smooth_slope P)
      (smooth_gap P h.level_pos h.subcrit h.factor_pos h.target_pos) h.slope_neg h.disc
  exact (smooth_q P).prodMk (((smooth_base P true).add
    (ha.smul contDiffAt_const)).prodMk (smooth_interaction P))

theorem Regular.eq (h : Regular P x) :
    strength P (triple P x) = level P x ∧
    level P x ^ 2 * phiVal P (triple P x) = 1 :=
  calibration P h.level_pos h.factor_pos h.target_pos h.slope_neg h.disc

theorem regular_nhds (h : Regular P x) : ∀ᶠ y in 𝓝 x, Regular P y := by
  have hi := smooth_interaction (x := x) P
  have hsub : ContinuousAt (fun y => cg P.η * interaction P y ^ 2) x :=
    continuousAt_const.mul (hi.continuousAt.pow 2)
  have hf := smooth_factor P h.subcrit
  have ht := smooth_target P h.level_pos h.subcrit h.factor_pos
  have hg := smooth_gap P h.level_pos h.subcrit h.factor_pos h.target_pos
  have hs := smooth_slope (x := x) P
  have hd : ContinuousAt (fun y => slope P y ^ 2 - 4 * quad P i j * gap P y) x :=
    (hs.continuousAt.pow 2).sub (continuousAt_const.mul hg.continuousAt)
  filter_upwards [(smooth_level P).continuousAt.eventually (lt_mem_nhds h.level_pos),
    hsub.eventually (gt_mem_nhds h.subcrit), hf.continuousAt.eventually (lt_mem_nhds h.factor_pos),
    ht.continuousAt.eventually (lt_mem_nhds h.target_pos),
    hs.continuousAt.eventually (gt_mem_nhds h.slope_neg), hd.eventually (lt_mem_nhds h.disc)]
    with y hl hb hf ht hs hd
  exact ⟨hl,hb,hf,ht,hs,hd⟩

theorem regular_zero [NeZero ℓ] (hij : i < j) (ht : P.τ ≠ 0) (hb : P.B < 1) :
    Regular P (0 : Point i j g) := by
  have hs := slope_neg (g := g) P hij
  constructor
  · rw [level_zero, strength]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (star_pos P ht hb))
  · rw [interaction_zero]
    exact (show cg P.η * P.τ ^ 2 = P.B from P.graph_level).trans_lt hb
  · rw [interaction_zero]; exact factor_pos P ht hb
  · rw [target_zero P ht hb]
    have hr : 0 < rStar := by linarith [rStar_bounds.1]
    positivity
  · exact hs
  · rw [gap_zero P ht hb, mul_zero, sub_zero]
    exact sq_pos_of_ne_zero hs.ne

end GraphClustering.Cube
end
