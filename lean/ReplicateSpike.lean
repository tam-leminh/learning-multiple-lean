module

public import ReplicateMatrix
public import ThreeMarginal
public import Corollary27

/-! The same rank-one signal for a likelihood shift, a cycle score and a residual test. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {H : Op n} {a : Spike n p} {w v : E p}

def spike (ν : ℝ) (x : E n) (w : E p) : Spike n p :=
  ⟨x,direction w,√ν * ‖Three.U w‖⟩

def data (a : Spike n p) : Data n p := a.size • outer a.s a.t

theorem normalize (w : E p) : ‖Three.U w‖ • direction w = Three.U w := by
  by_cases hw : w = 0
  · simp [hw,direction,Three.U]
  · rw [Three.U,direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw),mul_one]

theorem dir_pair (v w : E p) : ⟪direction v,direction w⟫ = cosine v w := by
  rw [direction,direction,real_inner_smul_left,real_inner_smul_right,cosine,div_eq_mul_inv,
    mul_inv]
  ring

theorem spike_feature (ν : ℝ) (x : E n) (w : E p) :
    data (spike ν ((√(n:ℝ))⁻¹ • x) w) = feature ν x w := by
  have he (s : E n) : ‖Three.U w‖ • outer s (direction w) = outer s (Three.U w) := by
    conv_rhs => rw [← normalize w]
    ext i
    simp only [outer,PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul]
    ring
  rw [feature,Real.sqrt_mul (by positivity)]
  change (√(√((n:ℝ)*p)) * (√ν * ‖Three.U w‖)) • outer _ (direction w) =
    (√(√((n:ℝ)*p)) * √ν) • outer _ (Three.U w)
  rw [← mul_assoc,mul_smul,he]
  rfl

theorem matrix_smul (r : ℝ) (Y : Data n p) : matrix (r • Y) = r • matrix Y := by
  simp [matrix,Finset.smul_sum,smul_smul]

theorem matrix_add (Y Z : Data n p) : matrix (Y+Z) = matrix Y + matrix Z := by
  simp [matrix,add_smul,sum_add_distrib]

theorem data_matrix (a : Spike n p) : matrix (data a) = a.mat := by
  rw [data,matrix_smul,matrix_outer,Spike.mat]

def coord (h : Sym H) (a : Spike n p) (c : ℕ → ℝ) : Coordinate (Fin n) (Fin p) :=
  ⟨entries H,symm_entries h,a.α^2,sq_nonneg _,a.s.ofLp,a.t.ofLp,c⟩

theorem coord_level (h : Sym H) (ht : ‖a.t‖ = 1) (c : ℕ → ℝ) :
    (coord h a c).level = a.rate H := by
  change signal (entries H) (a.α^2) a.s.ofLp a.t.ofLp = _
  rw [signal,entries_apply,inner_dot,inner_dot,real_inner_self_eq_norm_sq,ht,
    one_pow,mul_one,Spike.rate]

theorem coord_offset (h : Sym H) (a : Spike n p) (ha : 0 ≤ a.α) (c : ℕ → ℝ) :
    (coord h a c).offset = noiseMatrix (data a).ofLp := by
  change Cycle.shift (cycleScale (Fin n) (Fin p)) (a.α^2) a.s.ofLp a.t.ofLp = _
  unfold Cycle.shift cycleScale
  rw [Fintype.card_fin,Fintype.card_fin,Real.sqrt_mul (by positivity),Real.sqrt_sq ha]
  ext i j
  rfl

theorem spike_rate {ν : ℝ} (hν : 0 ≤ ν) (x : E n) (w : E p) (H : Op n) :
    (spike ν x w).rate H = ν * ⟪x,H x⟫ * ‖Three.U w‖^2 := by
  simp only [Spike.rate,spike,mul_pow,Real.sq_sqrt hν]
  ring

theorem noise_add (Z Y : Data n p) :
    noiseMatrix (Z + Y).ofLp = noiseMatrix Z.ofLp + noiseMatrix Y.ofLp := by
  rfl


end GraphClustering.Replicate
end
