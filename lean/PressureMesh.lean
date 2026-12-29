module

public import PressureSample
public import PairGaussian

/-! Sum the sign-averaged product without paying for the number of mesh points. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.Degree
variable {ℓ : ℕ} {η : Param ℓ} {e e' : Triple ℓ} {δ R τ B M γ : ℝ}
variable {μ ν : ℕ → Measure ℝ}
variable {n : ℕ} {d : Fin n → ℕ} {v : Fin n → ℝ} {p : ℕ → ℝ} {ε : ℝ}


def height (ρ A : ℝ) := (envelope ρ A+30)*(1+2/A^2)

theorem height_pos (hr : 0 < ρ) (hA : 0 < A) : 0 < height ρ A := by
  have := envelope_pos hr hA
  unfold height
  positivity

theorem absorb {S T : ℝ} (hr : 0 < ρ) (hA : 0 < A) (hε : 0 ≤ ε)
    (hn : height ρ A*ε ≤ T/2*n) (x b : ℝ) :
    n * (S*b^2/2 - T*(b-A*x)^2) + (envelope ρ A+30)*ε*(x^2+b^2) ≤
      (n*S*b^2/2 + height ρ A*ε*b^2) - T/2*n*(b-A*x)^2 := by
  have hh : x^2+b^2 ≤ (1+2/A^2)*(b^2+(b-A*x)^2) := by
    field_simp
    linarith only [sq_nonneg (2*b-A*x),sq_nonneg (A*(b-A*x))]
  have := envelope_pos hr hA
  have hu := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (envelope ρ A+30)*ε)
  have hv := mul_le_mul_of_nonneg_right hn (sq_nonneg (b-A*x))
  unfold height at *
  linarith only [hu,hv]

def integrated (ν : ℕ → Measure ℝ) (d : Fin n → ℕ) (v : Fin n → ℝ) (ρ b x : ℝ) :=
  (∏ i, site (ν (d i)) (d i) x b (v i)) *
    exp (-((∑ i, (d i:ℝ))/2)*log (penalty ρ x))

theorem integrated_le (h : Laws η e' ν) (d : Fin n → ℕ)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) (√2)) (ρ b : ℝ) (hx : |x| ≤ 1) :
    integrated ν d v ρ b x ≤ exp (∑ i, exponent ν ρ |x| |b| (d i) (v i)) := by
  unfold integrated exponent
  rw [sum_sub_distrib,← sum_mul,← sum_div,sub_eq_add_neg,exp_add,Real.exp_sum,
    neg_mul,show penalty ρ |x| = penalty ρ x by rw [penalty,penalty,sq_abs]]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i _
    exact integral_nonneg (signed_nonneg _ hx b (v i))
  intro i _
  have := h.prob (d i)
  have hs := h.bounds (d i)
  have h₁ := abs_nonneg x
  have h₂ := abs_nonneg b
  have hu := zero_lt_one.trans_le (poly_nonneg (d i) h₁).1
  have hp := zero_lt_one.trans_le (kernel_one hs (ratio_bounds (d i) h₁).1 h₂ (hv i).1)
  have ht : 0 < site (ν (d i)) (d i) |x| |b| (v i) := by
    rw [site_eq hs _ h₁]
    exact mul_pos hu hp
  rw [exp_log ht]
  exact site_abs hs (d i) x b (hv i).1

theorem pressure_mesh [NeZero ℓ] (hg : Good η μ d v ε)
    (h : Laws η e μ) (h' : Laws η e' ν) (hp : LoadingPair μ ν |b| γ)
    (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e)
    (he' : Admissible η τ B e') (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hc : cg η*ρ < 1) (hj : 0 < endpointProduct η e e')
    (ht : e.2.2*e'.2.2 = ρ) (hs : A = slope η e e' ρ)
    (hε : 0 ≤ ε) (hn : 0 < n) (hsize : height ρ A*ε ≤ loss η e e' A/2*n)
    (hM : 0 < M) (hM' : M ≤ loss η e e' A/2*A^2) :
    meshSum ρ n (integrated ν d v ρ b) ≤ 4*halfCost M *
      exp (n*rawProduct η e e'*b^2/2 + height ρ A*ε*b^2) := by
  have hA : 0 < A := hs.symm ▸ slope_pos hr hc hj
  refine mesh_bound hn hr.le (abs_nonneg b) hA hM hM' _ ?_
  intro x hx
  refine (integrated_le h' d hg.support ρ b (hx.trans hr')).trans (exp_le_exp.mpr ?_)
  have hu := sample_pressure hg h h' hp hδ hη he he' hr hr' hc hj ht hs (abs_nonneg x) hx
    (abs_nonneg b)
  refine (hu.trans (absorb hr hA hε hsize |x| |b|)).trans_eq ?_
  rw [sq_abs b]

end GraphClustering.Pressure
end
