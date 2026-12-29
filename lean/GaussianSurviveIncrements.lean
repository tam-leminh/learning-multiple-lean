module

public import GaussianSurvive

/-! Deriving the covariance hypothesis from uncorrelated past and
future increments. The argument applies also at time zero. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GaussianSurvive


open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

theorem cross_after {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B X Y : Ω → ℝ} {t C₃ : ℝ}
    (ha : MemLp A 2 P) (hb : MemLp B 2 P) (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (va : cov[A,A;P] = t) (vb : cov[B,B;P] = t)
    (hl : cov[A,Y - B;P] = 0) (hr : cov[X - A,B;P] = 0)
    (hd : cov[X - A,Y - B;P] ≤ C₃) :
    cov[X,Y;P] ≤ t + C₃ := by
  have h := variance_nonneg (A-B) P
  rw [variance_sub ha hb] at h
  rw [covariance_self ha.aemeasurable] at va
  rw [covariance_self hb.aemeasurable] at vb
  rw [covariance_sub_left hx ha (hy.sub hb),hl,covariance_sub_right hx hy hb] at hd
  rw [covariance_sub_left hx ha hb] at hr
  linarith only [h,va,vb,hd,hr]

end GraphClustering.GaussianSurvive
end
