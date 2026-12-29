module

public import PropOneNullTilt

/-! A sign-overlap tail for the restricted likelihood at small angles. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


def bad (ε : ℝ) : Test n p ℓ :=
  fun _ _ x j _ => if ε < overlap (marks x) (marks j) then 1 else 0

theorem bad_valid (ε : ℝ) : Valid (bad (n := n) (ℓ := ℓ) (p := p) ε) :=
  fun _ _ _ _ => measurable_const

private theorem root_sum_le (hy : ∀ i, Pressure.root z i ∈ Set.Icc (0:ℝ) (√2))
    (ht : ∀ i, Pressure.root t i ∈ Set.Icc (0:ℝ) (√2)) (r : ℝ) :
    Pressure.interactionSum (Pressure.root z) r (marks x) j t ≤ 2 * |r| * n := by
  have hh (i : Fin n) : r * Pressure.root z i * √(t i) * spin (marks x i,(j i).2) ≤
      2*|r| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_spin,mul_one,abs_mul,abs_mul,abs_of_nonneg (hy i).1,
      abs_of_nonneg (sqrt_nonneg _),mul_assoc,mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (hy i).2 (ht i).2 (ht i).1
      (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by norm_num))) (abs_nonneg _)
  exact (sum_le_sum (fun i (_ : i ∈ univ) => hh i)).trans_eq (by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

theorem interaction_one (u : ℝ) :
    Pressure.interactionSum (Pressure.root 1) u (marks x) j 1 =
      u * dot (marks x) (marks j) := by
  simp [Pressure.interactionSum,Pressure.root,spin,dot,marks,mul_sum]

private theorem tilt_pair [NeZero ℓ] (s : Size δ T K b H n p) (h : Range P δ T)
    (hU : Restricted h K U) (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (hr : 2 * |beta P P n w v| ≤ u * ε / 2) :
    let c := ex (-(u*ε/2)*n)
    integrated P P U U H (bad ε) w v g a x z j t ≤
      tilt (flat P) δ T K u c g a x 1 j 1 + tilt (flat P) δ T K (-u) c g a x 1 j 1 := by
  intro c
  rw [integrated_eq P P U U H (bad_valid ε)]
  split
  case isFalse => exact zero_le
  rename_i hp
  have hx : window P (degree g) δ (Reference.cap δ T) K (T+1) x z :=
    s.rows.window h (hU.good _ hp.1.2)
  have hj : window P (degree g) δ (Reference.cap δ T) K (T+1) j t :=
    s.rows.window h (hU.good _ hp.2.2)
  by_cases ho : ε < overlap (marks x) (marks j)
  · have hd := (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp ho
    have ha := root_sum_le (x := x) (j := j) hx.2.2.2.2.1.support hj.2.2.2.2.1.support
      (beta P P n w v)
    have he : Pressure.interactionSum (Pressure.root z) (beta P P n w v) (marks x) j t ≤
        u * |dot (marks x) (marks j)| + -(u*ε/2)*n := by
      linarith only [ha,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left hd.le hu.le]
    have hcond : conditional P P (bad ε) g a x j w v z t = 1 := by
      simp [conditional,bad,ho]
    have hh := And.intro (window_flat h hx) (window_flat h hj)
    rw [hcond,mul_one,tilt,tilt,ite_eq_left hh,ite_eq_left hh,interaction_one,interaction_one,
      ← mul_add]
    apply mul_le_mul_right
    have hm : ∀ t : ℝ, ex t * c = ex (t + -(u*ε/2)*n) := by
      intro r
      unfold c ex
      rw [exp_add,ENNReal.ofReal_mul (exp_pos _).le]
    rw [hm,hm]
    rcases le_total 0 (dot (marks x) (marks j)) with hpos | hneg
    · rw [abs_of_nonneg hpos] at he
      exact le_add_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr he))
    · rw [abs_of_nonpos hneg,mul_neg,← neg_mul] at he
      exact le_add_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr he))
  · simp [conditional,bad,ho]

theorem small_mass [NeZero ℓ] (s : Size δ T K b H n p) (h : Range P δ T)
    (hU : Restricted h K U) (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (hu' : quadCost δ T * u ≤ ε / 4)
    (hr : 2 * |beta P P n w v| ≤ u * ε / 2) :
    massAt P P U U H (bad ε) w v ≤
      ENNReal.ofReal (2 * uniformCost δ T K * exp (-(u*ε/4)*n)) := by
  let c := ex (-(u*ε/2)*n)
  refine (joint_flat_le P _ (tilt (flat P) δ T K u c) (tilt (flat P) δ T K (-u) c)
    (fun _ _ _ _ _ _ => tilt_pair s h hU hn hu hr)).trans ?_
  refine (add_le_add (tilt_bound s.rows (range_flat h) u c)
    (tilt_bound s.rows (range_flat h) (-u) c)).trans ?_
  have hc := uniformCost_pos h.pos (zero_lt_one.trans_le h.big) K
  have he : -(u*ε/2)*n + quadCost δ T * n * u^2 ≤ -(u*ε/4)*n := by
    linarith only [mul_le_mul_of_nonneg_right hu' (show 0 ≤ u*n by positivity)]
  unfold c ex
  rw [neg_sq,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_add (by positivity)
    (by positivity),← two_mul,mul_left_comm (exp _),← exp_add]
  exact ENNReal.ofReal_le_ofReal (by rw [mul_assoc 2]; gcongr)

end GraphClustering.Recovery
end
