module

public import ReplicateTuning

/-! Uniform cost of exceptional angles and the volume of the small-angle region. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l A C E D b B c c₀ e T W : ℝ} {levels : ℕ → ℝ}
variable {t : Design b B}

def surcharge (m n : ℕ) (b A c₀ l : ℝ) :=
  (m*b/2)*A^2*excess l c₀*log n

def probeTolerance (c : ℝ) := 2+2/c

def volumeConst (b A : ℝ) := 6*√b*A

theorem surcharge_nonneg (hb : 1 ≤ b) (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (hn : 0 < n) (m : ℕ) (l A : ℝ) : 0 ≤ surcharge m n b A c₀ l := by
  have := (excess_range (l := l) hc hc').1
  have := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  unfold surcharge
  positivity

theorem short (hs : Side n p b) (m : ℕ) (hC : 0 < C)
    (hc : 0 < c₀) (hl : n*(max (l-1) 0)^3 ≤ c₀*log n)
    (hA : m*b*C * (√n*testScale A n^2) ≤ 1) :
    totalGrowth l C m n p * testScale A n^2 ≤ surcharge m n b A c₀ l + 1 := by
  have hn := hs.hn
  have hg := growth_nonneg l hC.le n
  have hp := hs.hp
  have hb : 0 < b := pos_of_mul_pos_left
    ((by positivity : 0 < (n:ℝ)).trans_le hs.aspect) (by positivity)
  unfold totalGrowth
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs.reverse (mul_nonneg (Nat.cast_nonneg m) hg))
    (sq_nonneg _)) ?_
  have he : n * (C/√n) = C*√n := by
    rw [mul_div_assoc',div_eq_iff (by positivity),mul_assoc,← sq,Real.sq_sqrt (by positivity),mul_comm]
  calc
    _ = m*b*(max (l-1) 0/2)*n*testScale A n^2 + m*b*C*(√n*testScale A n^2) := by
      unfold growth
      rw [show m*b*C*(√n*testScale A n^2) =
        m*b*(C*√n)*testScale A n^2 by ring,← he]
      ring
    _ ≤ m*b*(excess l c₀*rho n/2)*n*testScale A n^2 + 1 := by
      gcongr
      exact supercritical hn hc hl
    _ = surcharge m n b A c₀ l + 1 := by
      rw [surcharge,← rho_cube hn,testScale]
      ring

theorem width_fine (hs : Side n p b) (hlog : 1 ≤ log n) (hl : 1-l ≤ Path.scale n)
    (hA : 0 ≤ A) (hb : 0 ≤ b) :
    √p*testScale A n ≤ volumeConst b A*(1+clock l n)*exp (clock l n) := by
  have hn := hs.hn
  have ht := Real.sqrt_le_sqrt hs.reverse
  rw [Real.sqrt_mul hb] at ht
  have he : √n * Path.scale n = exp (clock l n) := by
    rw [clock_fine hn hl,Real.sqrt_eq_rpow,Path.scale,← Real.rpow_add (by positivity),
      Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  have ha : 0 ≤ rho n := (scale_pos hn).le.trans (scale_le_rho hlog)
  have hh : log n ≤ 6*(1+clock l n) := by rw [clock_fine hn hl]; linarith
  have hρ := (rho_le hlog).trans (mul_le_mul_of_nonneg_right hh (scale_pos hn).le)
  rw [testScale]
  refine (mul_le_mul ht (mul_le_mul_of_nonneg_left hρ hA) (by positivity) (by positivity)).trans ?_
  rw [volumeConst,← he]
  exact le_of_eq (by ring)

theorem reserve_small (m : ℕ) (b : ℝ) :
    Tendsto (fun n : ℕ => m*b*rho n + reserve m n/n) atTop (𝓝 0) := by
  have ht := log_scale 1 1 zero_lt_one
  simp only [Real.rpow_one,Real.rpow_neg_one] at ht
  have h := (rho_zero.const_mul ((m:ℝ)*b)).add (ht.const_mul ((m:ℝ)+2))
  rw [mul_zero,mul_zero,zero_add] at h
  refine h.congr fun n => ?_
  rw [reserve,div_eq_mul_inv,mul_assoc ((m:ℝ)+2)]

theorem high_event (t : Design b B) (m : ℕ) (hb : 1 ≤ b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b → ∀ l C, growth l C n ≤ rho n → 0 ≤ C →
      totalGrowth l C m n p + reserve m n ≤ p * (top t)^4/4 ∧
      totalGrowth l C m n p + reserve m n ≤ c*n := by
  have ht := top_pos t
  have hh := (reserve_small m b).eventually_le_const
    (by positivity : 0 < min c ((top t)^4/(4*b)))
  filter_upwards [hh] with n hn
  intro p hs l C hg hC
  have h0 := growth_nonneg l hC n
  have hp := hs.hn
  have hu := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at hu
  have hv : totalGrowth l C m n p ≤ m*b*rho n*n := by
    unfold totalGrowth
    rw [show (m:ℝ)*b*rho n*n = m*rho n*(b*n) by ring]
    have hr := h0.trans hg
    gcongr
    exact hs.reverse
  refine ⟨?_,(add_le_add_left hv _).trans (hu.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))⟩
  refine (add_le_add_left hv _).trans (hu.trans ?_)
  refine (mul_le_mul (min_le_right _ _) hs.aspect (by positivity) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

theorem medium (hs : Side n p b) (h : LargeA t m A)
    (hC : 0 ≤ C) (hg : growth l C n ≤ rho n) :
    totalGrowth l C m n p ≤ t.rate*n*testScale A n/16 := by
  have hu := (growth_nonneg l hC n).trans hg
  have hp := hs.hn
  have hb : 0 ≤ b*n := (Nat.cast_nonneg _).trans hs.reverse
  unfold totalGrowth
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg m)) hs.reverse
    (Nat.cast_nonneg p) (by positivity)
  refine h1.trans ?_
  have ht := mul_le_mul_of_nonneg_right h.first (show 0 ≤ n*rho n by positivity)
  rw [testScale]
  linarith only [ht]

theorem growth_limit (hn : 0 < n) (hlog : 1 ≤ log n)
    (hC : C/√n ≤ 1/4*Path.scale n) (hl : max (l-1) 0 ≤ rho n) :
    growth l C n ≤ rho n := by
  unfold growth
  linarith only [hC,hl,scale_le_rho hlog,scale_pos hn]

theorem alignment (hn : 0 < n) (hlog : 1 ≤ log n) (hc : 0 < c)
    (hu : 1-l ≤ Path.scale n) (hl : max (l-1) 0 ≤ rho n) (he : e ≤ rho n)
    (hg : growth l C n ≤ rho n) (hA : 1 ≤ A) (b : ℝ) :
    e+|1-l| ≤ 2*testScale A n ∧
    gain l C n + decayRate b c * exp (-clock l n)^2 ≤ c*((probeTolerance c-2)*testScale A n) := by
  have hp := scale_le_rho hlog
  have ht := le_mul_of_one_le_left ((scale_pos hn).le.trans hp) hA
  have hx : |1-l| ≤ rho n := abs_le.mpr
    ⟨by linarith only [hl,le_max_left (l-1) 0],hu.trans hp⟩
  rw [clock_sq hn,show floorGap l n = Path.scale n from
    max_eq_right (max_le hu (scale_pos hn).le)]
  have h1 := mul_le_mul_of_nonneg_right (show decayRate b c ≤ 1/4 from min_le_right _ _)
    (scale_pos hn).le
  have h2 : gain l C n ≤ growth l C n := by
    unfold growth gain
    linarith only [le_max_left (l-1) 0]
  rw [testScale,probeTolerance,add_sub_cancel_left,← mul_assoc c,mul_div_cancel₀ _ hc.ne']
  constructor <;> linarith only [h1,h2,hp,hx,ht,he,hg,scale_pos hn]


end GraphClustering.Replicate
end
