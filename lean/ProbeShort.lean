module

public import ProbeMaximum

/-! A deterministic short block. Both signs of the initial alignment are allowed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {d : Regime n p} {B : ℝ} {e : Start p} {z : Sample n p}


structure Short (d : Regime n p) (B : ℝ) : Prop where
  pos : 0 < B
  slope : |d.σ - 1| ≤ B*d.r
  total : 9*d.m*d.r ≤ d.κ
  drift : (3*B+4)*d.m*d.r ≤ 1/4

def Angle (t w : E p) (r : ℝ) := r ≤ |⟪t,w⟫| ∧ |⟪t,w⟫| ≤ 2*r

theorem align_zero (d : Regime n p) (e : Start p) (z : Sample n p) :
    alignAt d e 0 z = ⟪d.a.t,z.1⟫ := by simp [alignAt,align,Trial.state,run,initial,Q]

theorem Short.live_of_small (h : Short d B) (hi : i < d.m)
    (hh : ∀ k ≤ i, |alignAt d e k z| ≤ 3*d.r) : live d e z i := by
  apply (live_iff d e z i).mpr
  intro k hk
  refine ⟨hh k hk,?_⟩
  calc
    _ ≤ ∑ _j ∈ range (k+1), (3*d.r)^2 := by
      apply sum_le_sum
      intro j hj
      exact sq_le_sq.mpr ((hh j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk)).trans
        (le_abs_self _))
    _ = ((k+1:ℕ):ℝ) * (3*d.r)^2 := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ d.m * (3*d.r)^2 := by gcongr; omega
    _ ≤ d.κ*d.r := by nlinarith only [mul_le_mul_of_nonneg_right h.total d.rpos.le]

theorem Short.step (h : Short d B) (hu : Recursion d e (1/16) z) (hi : i < d.m)
    (hl : live d e z i) :
    |alignAt d e (i+1) z - alignAt d e i z - noiseAt d e i z| ≤ (3*B+4)*d.r^2 ∧
      1/2 ≤ gainAt d e i z := by
  obtain ⟨he,hε,hg⟩ := hu i hi hl
  have hh := ((live_iff d e z i).mp hl i le_rfl).1
  have hr := d.rpos
  have hb := h.pos
  constructor
  · rw [he,show ∀ a b c x : ℝ, a*x+b+c-x-b = (a-1)*x+c by intros; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hx := mul_le_of_le_one_left hr.le d.xsmall
    nlinarith only [hε,mul_le_mul h.slope hh (abs_nonneg _) (mul_nonneg hb.le hr.le),
      mul_le_mul_of_nonneg_left hh hr.le,mul_le_mul_of_nonneg_left hx hr.le,sq_nonneg d.r]
  · have hm : (1:ℝ) ≤ d.m := by exact_mod_cast d.mn
    have ht : (3*B+4)*d.r ≤ 1/4 := by
      refine le_trans ?_ h.drift
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hm) hr.le
    nlinarith [(abs_le.mp hg).1,(abs_le.mp h.slope).1]

theorem Short.stays (h : Short d B) (hu : Recursion d e (1/16) z)
    (he : Angle d.a.t z.1 d.r)
    (hf : ∀ j ≤ d.m, |fluctuation d e z j| < d.r/4) :
    ∀ j ≤ d.m, d.r/2 ≤ |alignAt d e j z| ∧ |alignAt d e j z| ≤ 3*d.r := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    let f := fun i => alignAt d e (i+1) z - alignAt d e i z - noiseAt d e i z
    have hs : |∑ i ∈ range j, f i| ≤ d.r/4 := by
      have hr := d.rpos
      have hb := h.pos
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range j, (3*B+4)*d.r^2 := by
          refine sum_le_sum fun i hi => ?_
          have hi' := mem_range.mp hi
          have hi'' := hi'.trans_le hj
          exact (h.step hu hi'' (h.live_of_small hi'' fun k hk =>
            (ih k (hk.trans_lt hi') ((hk.trans hi'.le).trans hj)).2)).1
        _ = (j:ℝ) * ((3*B+4)*d.r^2) := by rw [sum_const,card_range,nsmul_eq_mul]
        _ ≤ d.m * ((3*B+4)*d.r^2) := by gcongr
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h.drift hr.le]
    have hx : |alignAt d e j z - alignAt d e 0 z| ≤ d.r/2 := by
      unfold f at hs
      rw [sum_sub_distrib,sum_range_sub (fun k => alignAt d e k z)] at hs
      have ht := abs_sub_le (alignAt d e j z - alignAt d e 0 z) (fluctuation d e z j) 0
      rw [sub_zero,sub_zero] at ht
      have hf' := hf j hj
      unfold fluctuation at ht hf'
      linarith
    have ht := abs_abs_sub_abs_le (alignAt d e j z) (alignAt d e 0 z)
    rw [align_zero] at hx ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp (ht.trans hx)
    constructor <;> linarith [he.1,he.2,d.rpos]

theorem Short.reject (h : Short d B) (hu : Recursion d e (1/16) z)
    (he : Angle d.a.t z.1 d.r)
    (hf : ∀ j ≤ d.m, |fluctuation d e z j| < d.r/4)
    (hy : ¬ EnergyMiss d e (range d.m) (1/32) z) :
    d.m*d.r^2/16 < statisticAt d (range d.m) z := by
  have hs := h.stays hu he hf
  have hl (i) (hi : i ∈ range d.m) := h.live_of_small (mem_range.mp hi)
    (e := e) (z := z) fun k hk => (hs k (hk.trans (mem_range.mp hi).le)).2
  have hx : d.m*(d.r^2/8) ≤ ∑ i ∈ range d.m, alignAt d e i z ^ 2 * gainAt d e i z := by
    rw [← card_range d.m,← nsmul_eq_mul,← sum_const,card_range]
    apply sum_le_sum
    intro i hi
    have ht := (hs i (mem_range.mp hi).le).1
    have hh := (h.step hu (mem_range.mp hi) (hl i hi)).2
    have hr := d.rpos
    have hm : (d.r/2)^2 ≤ alignAt d e i z ^ 2 := by
      rw [← sq_abs (alignAt d e i z)]
      gcongr
    nlinarith only [hm,mul_le_mul_of_nonneg_left hh (sq_nonneg (alignAt d e i z))]
  have ht := (abs_le.mp (le_of_not_gt (fun h' => hy ⟨hl,h'⟩))).1
  rw [card_range] at ht
  have hm : (0:ℝ) < d.m := by exact_mod_cast d.mn
  linarith [mul_pos hm (pow_pos d.rpos 2)]

end GraphClustering.Probe
end
