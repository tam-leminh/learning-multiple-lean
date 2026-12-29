module

public import ProbeNull

/-! Signal normalization in a rectangular query pair. The left and right
coefficients need not agree. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


structure Spike (n p : ℕ) where
  s : E n
  t : E p
  α : ℝ

def Spike.size (a : Spike n p) := √(√((n:ℝ)*p)) * a.α
def Spike.mat (a : Spike n p) := a.size • rankOne ℝ a.s a.t
def Spike.left (a : Spike n p) := a.size / √n
def Spike.right (a : Spike n p) := a.size / √p
def Spike.rate (a : Spike n p) (H : Op n) := a.α^2 * ⟪a.s,H a.s⟫

theorem size_sq (a : Spike n p) : a.size^2 = √n * √p * a.α^2 := by
  rw [Spike.size,mul_pow,Real.sq_sqrt (by positivity),Real.sqrt_mul (by positivity)]

theorem left_right (a : Spike n p) (hn : 0 < n) (hp : 0 < p) :
    a.left * a.right = a.α^2 := by
  rw [Spike.left,Spike.right,div_mul_div_comm,← sq,size_sq]
  field_simp

theorem left_ratio (a : Spike n p) (hn : 0 < n) (hp : 0 < p) :
    ratio n p * a.left^2 = a.α^2 := by
  rw [ratio,Real.sqrt_div (by positivity), Spike.left,div_pow,size_sq]
  field_simp

theorem mat_left (a : Spike n p) (x : E p) :
    (√n)⁻¹ • a.mat x = (a.left*⟪a.t,x⟫) • a.s := by
  rw [Spike.mat,smul_apply,rankOne_apply,smul_smul,smul_smul,Spike.left]
  congr 1
  ring

theorem mat_right (a : Spike n p) (x : E n) :
    (√p)⁻¹ • adjoint a.mat x = (a.right*⟪a.s,x⟫) • a.t := by
  apply ext_inner_right ℝ
  intro y
  rw [real_inner_smul_left,adjoint_inner_left, Spike.mat,smul_apply,rankOne_apply,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,Spike.right,
    real_inner_comm a.s x]
  ring

theorem left_le {L : ℝ} (a : Spike n p) (hn : 0 < n) (hL : 1 ≤ L)
    (ha : |a.α| ≤ L) (hp : (p:ℝ) ≤ L*n) : |a.left| ≤ L^2 := by
  have hh : √p ≤ L*√n := by
    have hl := (show 0 ≤ L by linarith)
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,hp.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))⟩
  have hl : 0 ≤ L := by linarith
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [sq_abs,Spike.left,div_pow,size_sq, div_le_iff₀ (by positivity)]
  calc
    _ ≤ √n * (L*√n) * L^2 := by
      have h : a.α^2 ≤ L^2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
      gcongr
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right hL
        (show 0 ≤ L^3 * (√n)^2 by positivity)]

theorem right_le {L : ℝ} (a : Spike n p) (hp : 0 < p) (hL : 1 ≤ L)
    (ha : |a.α| ≤ L) (hn : (n:ℝ) ≤ L*p) : |a.right| ≤ L^2 := by
  simpa only [Spike.left,Spike.size,Spike.right,mul_comm (p:ℝ) (n:ℝ)] using
    left_le (⟨a.t,a.s,a.α⟩ : Spike p n) hp hL ha hn

end GraphClustering.Probe
end
