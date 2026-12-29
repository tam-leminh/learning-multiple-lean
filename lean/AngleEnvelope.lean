module

public import AngleDensity

/-! The angular envelope (76) and support, with explicit constants. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Angular

variable {n p : ℕ}


def exponent (l Δ C c : ℝ) (n p : ℕ) (y : ℝ) :=
  ((l-1)/2 + C/√n - c*Δ^2)*y^2 - y^4/(4*p)

def envelope (l Δ C c : ℝ) (n p : ℕ) (y : ℝ) :=
  ENNReal.ofReal C * (ex (exponent l Δ C c n p y) + ex (-c*n))

def Supported (p : ℕ) (f : ℝ → ℝ≥0∞) :=
  ∀ y, y ∉ Set.Icc 0 (√p) → f y = 0

theorem angular_envelope {l Δ C c d : ℝ} {L : ℝ≥0∞} {F : Weight p}
    (hp : 3 ≤ p) (hC : 4*exp 3 ≤ C) (y : ℝ)
    (hg : decay p y + d ≤ 3 + exponent l Δ C c n p y)
    (h : ∀ w v, scaled w v = y → F w v ≤ ex d * L ∧ (2*√p < ‖v‖ → F w v = 0)) :
    density F y ≤ L * envelope l Δ C c n p y := by
  by_cases hy : y ∈ band p
  · have h' : 4 * ex 3 ≤ ENNReal.ofReal C := by
      rw [ex,← ENNReal.ofReal_ofNat (n := 4),← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hC
    refine (density_bound hp hy h).trans ?_
    rw [← mul_assoc,mul_comm _ L,envelope]
    apply mul_le_mul_right
    rw [mul_assoc,← ex_mul]
    calc
      _ ≤ 4 * ex (3 + exponent l Δ C c n p y) := mul_le_mul_right (ex_mono hg) _
      _ ≤ _ := by
        rw [ex_mul,← mul_assoc]
        exact mul_le_mul' h' le_self_add
  · simp [density,hy]

end GraphClustering.Angular
end
