module

public import ProbeConclusions

/-! Choice of constants independent of dimensions, starting law and energy threshold. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {b θ r ξ : ℝ} {m : ℕ}


def cap (b : ℝ) := 10*b^2
def guardSize (b : ℝ) := 10*(cap b)^3

structure Tuning (b θ : ℝ) where
  big : 2 ≤ b
  ε : ℝ
  D : ℝ
  κ : ℝ
  β : ℝ
  ω : ℝ
  r₀ : ℝ
  epos : 0 < ε
  esmall : ε ≤ 1/4
  accuracy : 64*cap b*ε ≤ θ
  Dbig : 1 ≤ D
  traceLoss : 2*b/D^2 ≤ ε/16
  kpos : 0 < κ
  ksmall : κ ≤ ε
  kproj : 2*D*guardSize b*√κ ≤ cap b/2
  kgain : 20*cap b*(guardSize b)^3*κ ≤ ε/2
  bpos : 0 < β
  budget : 32*(cap b)^2*D^2*β ≤ κ
  opos : 0 < ω
  osmall : ω ≤ ε/16
  rpos : 0 < r₀
  rsmall : r₀ ≤ 1
  rscale : r₀*D*cap b ≤ 1/4
  rshift : 6*(cap b)^2*D*√r₀ ≤ 1
  rmean : 64*(cap b)^2*(guardSize b)^2*r₀ ≤ ε
  rclip : b^4*√r₀ ≤ ε/2

theorem positive_small {A B : ℝ} (h : 0 < B) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, A*x ≤ B ∧ A*√x ≤ B := by
  have hx : ContinuousAt (fun x : ℝ => A*x) 0 := by fun_prop
  have hy : ContinuousAt (fun x : ℝ => A*√x) 0 := by fun_prop
  have h₁ := hx.eventually (gt_mem_nhds (show A*0 < B by simpa using h))
  have h₂ := hy.eventually (gt_mem_nhds (show A*√0 < B by simpa using h))
  exact ((h₁.and h₂).mono (fun _ hu => ⟨hu.1.le,hu.2.le⟩)).filter_mono nhdsWithin_le_nhds

theorem tuning_exists (hb : 2 ≤ b) (ht : 0 < θ) : Nonempty (Tuning b θ) := by
  let L := cap b
  let G := guardSize b
  have hb' : 0 < b := by linarith
  have hl : 0 < L := by unfold L cap; positivity
  let ε := min (1/4 : ℝ) (θ/(64*L))
  have he : 0 < ε := by unfold ε; positivity
  have he' : 64*L*ε ≤ θ := (le_div_iff₀' (by positivity : 0 < 64*L)).mp (min_le_right _ _)
  let D := 1+32*b/ε
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hd' : 0 < D := zero_lt_one.trans_le hd
  have hd'' : 2*b/D^2 ≤ ε/16 := by
    have hx : 32*b ≤ D*ε := by
      rw [← div_le_iff₀ he]
      exact le_add_of_nonneg_left zero_le_one
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show D ≤ D^2 by nlinarith) he.le]
  obtain ⟨κ,hk,hk₁,hk₂,hk₃⟩ := (eventually_mem_nhdsWithin.and
    ((positive_small (A := 1) he).and ((positive_small (A := 2*D*G)
      (half_pos hl)).and (positive_small (A := 20*L*G^3) (half_pos he))))).exists
  have hk' : 0 < κ := hk
  let β := κ/(32*L^2*D^2)
  have hh : 32*L^2*D^2*β ≤ κ := (le_div_iff₀' (by positivity : 0 < 32*L^2*D^2)).mp le_rfl
  obtain ⟨u,hu,h₁,h₂,h₃,h₄,h₅⟩ := (eventually_mem_nhdsWithin.and
    ((positive_small (A := 1) zero_lt_one).and ((positive_small (A := D*L)
      (by norm_num : (0:ℝ) < 1/4)).and ((positive_small (A := 6*L^2*D) zero_lt_one).and
      ((positive_small (A := 64*L^2*G^2) he).and (positive_small (A := b^4) (half_pos he))))))).exists
  exact ⟨⟨hb,ε,D,κ,β,ε/16,u,he,min_le_left _ _,he',hd,hd'',hk',by simpa using hk₁.1,
    hk₂.2,hk₃.1,by unfold β; positivity,hh,by positivity,le_rfl,hu,
    by simpa using h₁.1,by simpa only [mul_assoc,mul_left_comm,mul_comm,L] using h₂.1,
    h₃.2,h₄.1,h₅.2⟩⟩

theorem Tuning.clarge (c : Tuning b θ) : 10 ≤ cap b := by unfold cap; nlinarith [c.big]
theorem Tuning.cpos (c : Tuning b θ) : 0 < cap b := by linarith [c.clarge]
theorem Tuning.cone (c : Tuning b θ) : 1 ≤ cap b := by linarith [c.clarge]
theorem Tuning.dpos (c : Tuning b θ) : 0 < c.D := by linarith [c.Dbig]
theorem Tuning.bounds (c : Tuning b θ) : b ≤ cap b/2 ∧ b^2 ≤ cap b := by
  unfold cap; constructor <;> nlinarith [c.big]
theorem Tuning.klt (c : Tuning b θ) : c.κ < 1 := by linarith [c.esmall,c.ksmall]
theorem Tuning.omega (c : Tuning b θ) (hr : r ≤ c.r₀) : c.ω*r ≤ 1 := by
  exact (mul_le_of_le_one_right c.opos.le (hr.trans c.rsmall)).trans
    (by linarith [c.osmall,c.esmall])

structure Side (n p : ℕ) (b : ℝ) : Prop where
  hn : 0 < n
  hp : 0 < p
  aspect : (n:ℝ) ≤ b*p
  reverse : (p:ℝ) ≤ b*n

structure Inputs (a : Spike n p) (H : Op n) (b ω r : ℝ) : Prop extends Side n p b where
  unit : ‖a.t‖ = 1
  alpha : b⁻¹ ≤ a.α ∧ a.α ≤ b
  symm : Sym H
  size : ‖a.s‖ + ‖(H^2) a.s‖ + tr (H^4)/n ≤ b
  second : |tr (H^2)/n - 1| ≤ ω*r
  rate : a.rate H ∈ Set.Icc (0:ℝ) 2

structure Scale (c : Tuning b θ) (n m : ℕ) (r ξ : ℝ) : Prop where
  rpos : 0 < r
  rle : r ≤ c.r₀
  mn : 0 < m
  horizon : (m:ℝ) ≤ c.β*n*r^2
  xpos : 0 < ξ
  xle : ξ ≤ 1
  total : m*r*ξ^2 ≤ c.κ

theorem Scale.restrict {c : Tuning b θ} (h : Scale c n m r ξ) :
    32*(cap b)^2*c.D^2*m ≤ c.κ*n*r^2 := by
  refine (mul_le_mul_of_nonneg_left h.horizon (by positivity : 0 ≤ 32*(cap b)^2*c.D^2)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right c.budget (show 0 ≤ (n:ℝ)*r^2 by positivity)]

theorem Scale.small {c : Tuning b θ} (h : Scale c n m r ξ) (hs : Side n p b) :
    m < n ∧ m < p := by
  have hb := c.cone
  have hn : (0:ℝ) < n := by exact_mod_cast hs.hn
  have h₁ : cap b ≤ 32*(cap b)^2*c.D^2 := by
    refine le_trans (b := 32*(cap b)^2) (by nlinarith) ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ c.Dbig)
  have hm : cap b * m < n := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ m)).trans_lt
      (h.restrict.trans_lt ?_)
    have hh := pow_le_one₀ h.rpos.le (h.rle.trans c.rsmall) (n := 2)
    exact (mul_le_of_le_one_right (mul_nonneg c.kpos.le hn.le) hh).trans_lt
      (mul_lt_of_lt_one_left hn c.klt)
  have he := (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ m) hb).trans_lt hm
  have hp : (m:ℝ) < p := by
    apply lt_of_mul_lt_mul_left _ c.cpos.le
    exact (hm.trans_le hs.aspect).trans_le
      (mul_le_mul_of_nonneg_right (by linarith [c.bounds.1]) (by positivity))
  exact ⟨by exact_mod_cast he,by exact_mod_cast hp⟩

end GraphClustering.Probe
end
