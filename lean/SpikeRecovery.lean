module

public import SpikeParameters
public import SpikeProbability
public import SpikeDirection

/-! Deterministic conditioning and the measurable direction used for sign prediction. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


variable {B ν A T s₀ L η δ ε : ℝ} {K : Op n} {x : E n} {w : E p} {Z : Rect n p}

def observation (ν : ℝ) (x : E n) (w : E p) (Z : Rect n p) :=
  Z + √(ν/√((n:ℝ)*p)) • rankOne ℝ x w

def objective (s₀ : ℝ) (K : Op n) (Y : Rect n p) :=
  (positive K).weighted (aspectRoot n p*s₀) Y

/-- This event is independent of the procedure used to choose a maximizing
right singular vector. -/
def Success (L δ ν s₀ : ℝ) (K : Op n) (x : E n) (w : E p) (Z : Rect n p) :=
  Margin L ((positive K).edge (aspectRoot n p*s₀) p + δ) δ (unit w)
    (objective s₀ K (observation ν x w Z))

def cosine (L δ : ℝ) := (δ/2)/(6*(vectorBound L)^2)

theorem success_measurable (L δ ν s₀ : ℝ) (K : Op n) (x : E n) (w : E p) :
    MeasurableSet {Z | Success L δ ν s₀ K x w Z} := by
  have hc : Continuous (observation ν x w) := continuous_id.add continuous_const
  exact (margin_measurable _ _ _ _).preimage
    (((positive K).weighted_cont _).comp hc).measurable

theorem success_overlap (h : Choice B ν A T s₀ L η) (hd : Small L δ)
    (g : Data B A T η K x w) (he : Success L δ ν s₀ K x w Z)
    {u : E p} (hu : ‖u‖ = 1)
    (hm : ‖objective s₀ K (observation ν x w Z)‖^2 - δ/2/2 ≤
      ‖objective s₀ K (observation ν x w Z) u‖^2) :
    cosine L δ * ‖w‖ ≤ |⟪u,w⟫| := by
  have hy : cosine L δ ≤ |⟪u,unit w⟫| := (h.bounds g).overlap hd rfl he hu hm
  rw [unit,real_inner_smul_right,abs_mul,abs_of_nonneg (by positivity),mul_comm,← div_eq_mul_inv] at hy
  exact (le_div_iff₀ (norm_pos_iff.mpr (h.nonzero g))).mp hy

theorem success_uniform (h : Choice B ν A T s₀ L η) (hd : Small L δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (K : Op n) (x : E n) (w : E p),
      Data B A T η K x w →
        (iid n p).real {Z | ¬ Success L δ ν s₀ K x w Z} ≤ ε := by
  filter_upwards [uniform_margin h.Llarge hd he] with n hn p K x w g
  have hu := hn p _ _ _ (h.bounds g) _ (h.unit_norm g)
  simpa only [Success,observation,objective,shift_rank ν x (h.nonzero g)] using hu

theorem cosine_pos (hL : 1 ≤ L) (hd : Small L δ) : 0 < cosine L δ := by
  have hl := zero_lt_one.trans_le hL
  have hh := hd.pos
  unfold cosine vectorBound
  positivity

/-- Every exact maximizer satisfies the same lower bound on absolute cosine. -/
theorem all_maximizers (h : Choice B ν A T s₀ L η) (hd : Small L δ)
    (g : Data B A T η K x w) (he : Success L δ ν s₀ K x w Z)
    {u : E p} (hu : ‖u‖ = 1)
    (hm : ‖objective s₀ K (observation ν x w Z) u‖ =
      ‖objective s₀ K (observation ν x w Z)‖) :
    cosine L δ * ‖w‖ ≤ |⟪u,w⟫| := by
  apply success_overlap h hd g he hu
  rw [hm]
  exact sub_le_self _ (half_pos (half_pos hd.pos)).le

/-- Uniform conditional bound for the measurable near maximizer. Here x and
w have the unnormalized scales in the model. -/
theorem direction_uniform (hB : 1 ≤ B) (hν : 0 < ν) (hA : 0 < A) (hT : 0 < T)
    (hs : 1/(ν*A) < s₀) (hs' : s₀ < 1/√T) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (n:ℝ) ≤ B*p → (p:ℝ) ≤ B*n →
      ∀ (K : Op n) (x : E n) (w : E p), Probe.Sym K → ‖K‖ ≤ B →
        ‖x‖^2 ≤ B*n → A-η ≤ ⟪x,K x⟫/n → tr (K^2)/n ≤ T+η → |‖w‖^2/p-1| ≤ η →
        (noise (Fin n) (Fin p)).real {Z | |⟪direction (√((p:ℝ)/n)*s₀) K
          (Z + √(ν/√((n:ℝ)*p)) • rankOne ℝ x w),w⟫| < c*‖w‖} ≤ ε := by
  obtain ⟨L,η,h⟩ := choice_exists hB hν hA hT hs hs'
  obtain ⟨δ,hd⟩ := small_exists h.Llarge
  refine ⟨cosine L δ,η,cosine_pos h.Llarge hd,h.eta,?_⟩
  intro ε he
  have hp := half_pos (half_pos hd.pos)
  filter_upwards [success_uniform h hd he,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(δ/2/2)))]
    with n hn hn' hslack p hlow hhigh K x w hK hnorm hx hf ht hw
  have g : Data B A T η K x w :=
    ⟨hn',hlow,hhigh,hK,hnorm,hx,hf,ht,hw⟩
  refine le_trans (measureReal_mono ?_) (hn p K x w g)
  intro Z hz hgood
  let Y := observation ν x w Z
  have hnear := direction_max (aspectRoot n p*s₀) K Y hn' (Choice.ppos g)
  have hsize : 1/(n:ℝ) ≤ δ/2/2 := by
    rw [div_le_iff₀ (by exact_mod_cast hn' : 0 < (n:ℝ)),mul_comm]
    exact (div_le_iff₀ hp).mp hslack
  exact not_lt.mpr (success_overlap h hd g hgood
    (direction_unit (aspectRoot n p*s₀) K Y (Choice.ppos g))
    ((sub_le_sub_left hsize _).trans hnear)) hz

end GraphClustering.Spike
end
