module

public import ReplicateTransition

/-! All numerical conditions in the three distance regimes hold at a common sample size. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l A C E D b B c c₀ e T W : ℝ} {levels : ℕ → ℝ}
variable {t : Design b B}

theorem probeTolerance_pos (hc : 0 < c) : 0 < probeTolerance c := by
  unfold probeTolerance
  positivity

theorem regimes_event {t : Design b (probeTolerance c)} (ha : LargeA t m A)
    (hl : Critical levels c₀) (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (hb : 1 ≤ b) (hC : 0 < C) (hd : 0 < c) (E : ℝ) :
    ∀ᶠ n in atTop, ∀ p, Side n p b → ∀ e ≤ E*Path.scale n,
      Regimes t m n p (last (levels n) n) (levels n) C c e (testScale A n)
        (clock (levels n) n) (volumeConst b A) (surcharge m n b A c₀ (levels n)) := by
  have h0 := (sqrt_test_zero A).const_mul ((m:ℝ)*b*C)
  have h1 := (test_zero A).const_mul (probeTolerance c)
  rw [mul_zero] at h0 h1
  filter_upwards [log_inf.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0,
    hl.2,positive_excess hl hc hc',direction_small C,error_small E,
    (clock_inf hl.1).eventually (eventually_ge_atTop 16),
    outer_event hl hc hc' hC hd,high_event t m hb hd,
    h0.eventually_le_const zero_lt_one,h1.eventually_le_const zero_lt_one,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)]
    with n hlog hn hu hρ hs he ht ho hh hL hB hbn
  intro p hp e he'
  have hA := ha.one
  have hR := (scale_pos hn).trans_le (test_lower hA hlog)
  have hg := growth_limit hn hlog hs hρ
  refine ⟨hp,hb,hC,hd,(probeTolerance_pos hd).le,by unfold volumeConst; positivity,
    surcharge_nonneg hb hc hc' hn _ _ _,by linarith,last_ge ht,ho,?_⟩
  rcases le_total (Path.scale n) (1-levels n) with hx|hx
  · exact Or.inl (below_phase hn hx hs b c)
  have hh' := hh p hp (levels n) C hg hC.le
  have hpn : √p ≤ (n:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,hp.reverse.trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hbn (by positivity))⟩
  exact Or.inr ⟨⟨hR,short hp m hC hc hu hL,medium hp ha hC.le hg,
      (ha.reserve hn).1,hh'.1,hh'.2⟩,
    width_fine hp hlog hx (by linarith) (by linarith),hpn,test_size hn hA hlog,
    test_lower hA hlog,hB,alignment hn hlog hd hx hρ (he'.trans he) hg hA b⟩

def Cutoffs (l : ℝ) (n : ℕ) (C : ℝ) (κ : ℕ → ℝ) :=
  ∀ j ∈ Icc 1 (last l n), |κ j| ≤ C*clock l n

structure Ready (t : Design b (probeTolerance c)) (m n p : ℕ)
    (l A c₀ C e D : ℝ) : Prop where
  log : 1 ≤ Real.log n
  lower : 1/2 ≤ l
  cases : Regimes t m n p (last l n) l C c e (testScale A n) (clock l n)
    (volumeConst b A) (surcharge m n b A c₀ l)
  scores : ∀ κ, Cutoffs l n D κ → ScoreRange n m (last l n) b l e κ

theorem ready_event {t : Design b (probeTolerance c)} (ha : LargeA t m A)
    (hl : Critical levels c₀) (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (hb : 1 ≤ b) (hC : 0 < C) (hd : 0 < c) (hE : 0 ≤ E) (hD : 0 < D) :
    ∀ᶠ n in atTop, ∀ p, Side n p b → ∀ e ≤ E*Path.scale n,
      Ready t m n p (levels n) A c₀ C e D := by
  filter_upwards [log_inf.eventually (eventually_ge_atTop 1),
    hl.1.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    regimes_event ha hl hc hc' hb hC hd E,score_range_event m hl hc hc' hb hE hD]
    with n hu hl' hr hs
  exact fun p hp e he => ⟨hu,hl',hr p hp e he,hs e he⟩


end GraphClustering.Replicate
end
