module

public import ReplicateStrength
public import ReplicateThree

/-! Uniform deterministic inputs for the three-group experiment. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {b d C ε : ℝ} {r : Three.Rows n} {θ ϕ : Three.Law}
variable {x : E p × E n} {K : ℝ}

def groupH (r : Three.Rows n) (θ : Three.Law) (_ : Unit) := Three.H r θ
def groupSpike (r : Three.Rows n) (θ : Three.Law) (x : E p × E n) :=
  spike θ.ν (Three.X r θ x.2) x.1

theorem group_weight (r : Three.Rows n) (θ : Three.Law) (o : Unit) : WeightOK (groupH r θ o) :=
  ⟨Three.diag_sym _,Three.trace_normal r θ⟩

theorem group_kept {o : Unit} (h : (groups r θ K p).a o x ≠ 0) :
    Three.Keep r θ K x.1 x.2 := by
  by_contra hn
  exact h (by simp [groups,hn])

theorem group_lower (θ : Three.Law) (hb : 44 ≤ b) : b⁻¹ ≤ √θ.ν/2 := by
  have hu : Three.mag θ.q ≤ 2 := by
    have he := Three.mag_sq θ.q
    rw [Three.dot_sq] at he
    have hh := sum_le_sum (s := (univ : Finset Three.GroupIndex))
      (fun k _ => pow_le_pow_left₀ (θ.lower k) (θ.upper k) 2)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    norm_num at hh
    nlinarith
  exact amp_lower (by linarith) (by linarith : 8*Three.mag θ.q ≤ b)
    (by rw [θ.calibration]; norm_num) θ.positive (by linarith [θ.strength])

theorem group_dot (θ ϕ : Three.Law) : Three.dot ϕ.f θ.f = 1-Three.gap θ ϕ^2/2 := by
  rw [← Three.dot_gap]
  unfold Three.dot
  exact congrArg (· / 3) (sum_congr rfl fun i _ => mul_comm _ _)

theorem group_dot_bound (θ ϕ : Three.Law) : |Three.dot ϕ.f θ.f| ≤ 2 := by
  have hh : 0 ≤ Three.dot ϕ.f θ.f := div_nonneg
    (sum_nonneg fun i _ => mul_nonneg (ϕ.range i).1 (θ.range i).1) (by norm_num)
  rw [abs_of_nonneg hh,group_dot]
  nlinarith

def groupError (d ε : ℝ) (n : ℕ) :=
  2*(12*Three.margin ε/√n) + 2*(Three.constant d (Three.margin ε)/√n)

theorem group_forms (hθ : Three.Guarantee r θ d ε p) (hϕ : Three.Guarantee r ϕ d ε p)
    (hb : 44 ≤ b) (hd : Three.constant d (Three.margin ε)/√n ≤ 1/2) :
    Forms (groups r θ (Three.margin ε) p) (groups r ϕ (Three.margin ε) p)
      (groupH r θ) (groupSpike r ϕ) b 1 (Three.gap θ ϕ) (groupError d ε n) := by
  refine ⟨zero_le_one,Real.sqrt_nonneg _,?_,?_,fun _ => rfl,?_,?_⟩
  · intro o u hu
    exact (radial_bounds (hθ.forms _ _ (group_kept hu)).1 hd).2.2
  · intro u
    exact (spike_feature ϕ.ν (Three.scaleRows r ϕ u.2) u.1).symm
  · intro o v hv
    obtain ⟨hw,hx⟩ := hϕ.forms _ _ (group_kept hv)
    exact radial_regular (group_weight r θ o) hw hd (group_lower ϕ hb)
      (amp_upper (by linarith) (by linarith [ϕ.strength])) ((hx θ).1.trans hb)
  · intro o v hv
    obtain ⟨hw,hx⟩ := hϕ.forms _ _ (group_kept hv)
    rw [Real.sqrt_one,one_mul,← group_dot]
    exact radial_rate ϕ.positive.le hw hd (group_dot_bound θ ϕ) (hx θ).2


end GraphClustering.Replicate
end
