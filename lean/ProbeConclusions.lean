module

public import ProbeError

/-! The two high probability conclusions for a calibrated regime. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (d : Regime n p)
variable (e : Start p)

def probRate (L D ε κ : ℝ) := min (stepRate L D ε) (crossRate L D κ)
def probCost (c r ξ : ℝ) (n m : ℕ) := 12 * (m:ℝ≥0∞) * ex (-c*n*ξ^2*r^2)

theorem probRate_pos {L D ε κ : ℝ} (hl : 0 < L) (hd : 0 < D) (he : 0 < ε) (hk : 0 < κ) :
    0 < probRate L D ε κ := by unfold probRate stepRate crossRate tiltSize; positivity

def charge := probCost (probRate d.L d.D d.ε d.κ) d.r d.ξ n d.m

def runs (z : Sample n p) := fun i => (trial d e).state i z
def Holds (z : Sample n p) := Along d (runs d e z)

theorem holds_bound : (trial d e).law {z | ¬ Holds d e z} ≤ charge d := by
  have hh : {z | ¬ Holds d e z} ≤ᵐ[(trial d e).law] {z | ¬ Successful d e z} := by
    filter_upwards [(trial d e).start_unit] with z hz
    exact fun h h' => h (along_sample hz h')
  refine (measure_mono_ae hh).trans ((success_bound d e).trans ?_)
  let c := probRate d.L d.D d.ε d.κ
  let t := -c * n * d.ξ^2 * d.r^2
  have he : ex (failPower d) ≤ ex t := by
    apply ex_mono
    unfold failPower t
    gcongr
    exact min_le_left _ _
  have hc : ex (-crossRate d.L d.D d.κ * n * d.r^2) ≤ (d.m:ℝ≥0∞) * ex t := by
    have hm : 1 ≤ (d.m:ℝ≥0∞) := by exact_mod_cast d.mn
    refine le_trans (ex_mono ?_) (le_mul_of_one_le_left (by exact bot_le) hm)
    have hp : 0 < c := probRate_pos d.Lpos d.Dpos d.epos d.kpos
    have h₁ : c*d.ξ^2 ≤ crossRate d.L d.D d.κ := by
      refine le_trans (b := c) ?_ (min_le_right _ _)
      exact mul_le_of_le_one_right hp.le (pow_le_one₀ d.xpos.le d.xsmall)
    unfold t
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n:ℝ)*d.r^2 by positivity)]
  refine (add_le_add (mul_le_mul_right (mul_le_mul_right he _) _) hc).trans ?_
  change _ ≤ 12*(d.m:ℝ≥0∞)*ex t
  exact le_of_eq (by ring)

def live (z : Sample n p) (i : ℕ) := Before d (runs d e z) i

def statisticAt (J : Finset ℕ) (z : Sample n p) :=
  statistic d.K J z.1 (z.2 + d.a.mat)

def alignAt (i : ℕ) (z : Sample n p) := align d.a i ((trial d e).state i z)
def gainAt (i : ℕ) (z : Sample n p) := gain d.a d.K i ((trial d e).state i z)
def noiseAt (i : ℕ) (z : Sample n p) := (trial d e).value (ζ d) i z
def errorAt (i : ℕ) (z : Sample n p) :=
  alignAt d e (i+1) z - d.σ * alignAt d e i z - noiseAt d e i z

theorem live_iff (z : Sample n p) (i : ℕ) :
    live d e z i ↔ ∀ k ≤ i, |alignAt d e k z| ≤ 3*d.r ∧
      ∑ j ∈ range (k+1), alignAt d e j z ^ 2 ≤ d.κ*d.r := by
  have he (k) : spent d.a k (runs d e z k) =
      ∑ j ∈ range (k+1), alignAt d e j z ^ 2 := by
    refine sum_congr rfl fun j hj => ?_
    have hk := Nat.le_of_lt_succ (mem_range.mp hj)
    have hh : Q (runs d e z k) j = Q (runs d e z j) j := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k h ih =>
        rw [show Q (runs d e z (k+1)) = _ from (trial_move d e k z).append.2,
          Function.update_of_ne (by omega : j ≠ k+1)]
        exact ih (mem_range.mpr (by omega))
    rw [align,hh]; rfl
  simp only [live,Before,Below,he]
  rfl

def Recursion (θ : ℝ) (z : Sample n p) :=
  ∀ i < d.m, live d e z i →
    alignAt d e (i+1) z = d.σ*alignAt d e i z + noiseAt d e i z + errorAt d e i z ∧
    |errorAt d e i z| ≤ θ*d.r*(|alignAt d e i z|+d.ξ*d.r) ∧
    |gainAt d e i z - d.σ| ≤ θ*d.r

theorem rec_bound {θ : ℝ} (hθ : 64*d.L*d.ε ≤ θ) :
    (trial d e).law {z | ¬ Recursion d e θ z} ≤ charge d := by
  refine le_trans (measure_mono ?_) (holds_bound d e)
  intro z hn h
  apply hn
  intro i hi hl
  change Along d (runs d e z) at h
  have ha := h.active hi hl
  refine ⟨by rw [errorAt]; ring,?_,ha.close.trans ?_⟩
  · refine ((h.good i hi ha).recursion (h.step i) (h.frames i hi.le) ha).trans ?_
    have hx := d.xpos
    have hr := d.rpos
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ hr.le)
      (add_nonneg (abs_nonneg _) (by positivity))
  · have he : d.ε ≤ θ := by nlinarith [d.Lbig,d.epos]
    exact mul_le_mul_of_nonneg_right he d.rpos.le

def EnergyMiss (J : Finset ℕ) (u : ℝ) (z : Sample n p) :=
  (∀ i ∈ J, live d e z i) ∧
    u*J.card*d.r^2 < |statisticAt d J z - ∑ i ∈ J, alignAt d e i z ^ 2 * gainAt d e i z|

theorem energy_bound {J : Finset ℕ} (hJ : J ⊆ range d.m) {u : ℝ} (hu : 0 < u) :
    (trial d e).law {z | EnergyMiss d e J u z} ≤
      charge d + 2*ex (-energyRate d.L u * n * J.card * d.r^4) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (holds_bound d e) (stopped_energy d e hJ hu)))
  intro z hx
  rcases (show EnergyMiss d e J u z from hx) with ⟨hl,hx⟩
  by_cases h : Holds d e z
  · right
    change Along d (runs d e z) at h
    have he : ∑ k ∈ J, (trial d e).value (activePart d (residual d)) k z =
        statisticAt d J z - ∑ i ∈ J, alignAt d e i z ^ 2 * gainAt d e i z := by
      rw [statisticAt,statistic,← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have ha : Active d i ((trial d e).state i z) :=
        h.active (mem_range.mp (hJ hi)) (hl i hi)
      rw [Trial.value,activePart,ite_eq_left ha]
      rfl
    exact hx.le.trans_eq (congrArg abs he.symm)
  · exact Or.inl h

end GraphClustering.Probe
end
