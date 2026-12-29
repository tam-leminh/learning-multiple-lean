module

public import LoadInflatedSeries

/-! The single-vertex sign average is controlled by a quadratic exponential with the exact mixed coefficient. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.LoadingPath

open PairCount

variable {n p : ℕ} {u r A ν β x y : ℝ}

theorem abs_sinh (x : ℝ) : |sinh x| = sinh |x| := by
  have h (a : ℝ) (ha : 0 ≤ a) : 0 ≤ sinh a := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_self ha))) zero_le_two
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (h _ hx),abs_of_nonneg hx]
  have hh := h (-x) (neg_nonneg.mpr hx)
  rw [sinh_neg] at hh
  rw [abs_of_nonpos hx,sinh_neg,abs_of_nonpos (neg_nonneg.mp hh)]

theorem cosh_small (x : ℝ) : cosh x ≤ exp (x^2/2) := by
  have hh := Pressure.series_even (a := 1) (abs_nonneg x)
    (by positivity : 0 ≤ x^2/2) (by rw [sq_abs]; nlinarith) (by rw [sq_abs,one_mul])
  rw [cosh_abs] at hh
  linarith

theorem sinh_small (x : ℝ) : |sinh x| ≤ |x| * exp (x^2/2) := by
  rw [abs_sinh]
  exact Pressure.series_odd (abs_nonneg _) (by positivity) (by rw [sq_abs]; nlinarith)

theorem cosh_le (x β : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    cosh (x+β*w) ≤ exp (x^2/2) * cosh (|β| * w) + |x| * exp (x^2/2) * sinh (|β| * w) := by
  rw [cosh_add,show |β| * w = |β*w| by rw [abs_mul,abs_of_nonneg hw],cosh_abs,← abs_sinh]
  refine add_le_add (mul_le_mul_of_nonneg_right (cosh_small _) (cosh_pos _).le) ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (sinh_small _) (abs_nonneg _)

def kernel (u β : ℝ) (b : Bool) :=
  ∑ j : Fin 3, ∑ k : Fin 3, inflated u j * inflated u k *
    exp (β * bit b * √(j.val:ℝ) * √(k.val:ℝ))

theorem shifted_avg (u β x : ℝ) :
    (∑ b : Bool, (1/2:ℝ) * exp (x * bit b) * kernel u β b) =
      avg u (fun w => cosh (x+β*w)) := by
  rw [Fintype.sum_bool,kernel,kernel,avg,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [bit,ite_true,Bool.false_eq_true,ite_false,mul_one, mul_neg,W]
  rw [cosh_eq,neg_add,exp_add,exp_add]
  simp only [mul_assoc,neg_mul]
  ring

theorem avg_bound (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (β x : ℝ) :
    avg u (fun w => cosh (x+β*w)) ≤
      exp (x^2/2 + |x| * |β| * first u + β^2 * second u / 2) := by
  have hf : 0 ≤ first u := sq_nonneg _
  have hh : avg u (fun w => cosh (x+β*w)) ≤
      exp (x^2/2) * avg u (fun w => cosh (|β| * w)) +
        |x| * exp (x^2/2) * avg u (fun w => sinh (|β| * w)) := by
    unfold avg
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have hz : 0 ≤ W j k := by unfold W; positivity
    exact (mul_le_mul_of_nonneg_left (cosh_le x β hz)
      (mul_nonneg (inflated_nonneg hu hu' j) (inflated_nonneg hu hu' k))).trans_eq (by ring)
  have hβ := abs_nonneg β
  refine (hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (series_cosh hu hu' hβ) (by positivity))
    (mul_le_mul_of_nonneg_left (series_sinh hu hu' hβ) (by positivity)))).trans ?_
  rw [sq_abs,exp_add,exp_add]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|x| * |β| * first u)) (exp_pos _).le)
    (exp_pos _).le)

theorem avg_nonneg (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (β x : ℝ) :
    0 ≤ avg u (fun w => cosh (x + β*w)) := by
  exact sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg
    (mul_nonneg (inflated_nonneg hu hu' j) (inflated_nonneg hu hu' k)) (cosh_pos _).le

def linearized (a : Fin n → ℝ) (r u β h : ℝ) :=
  ∑ z : Fin n → Bool, ((1/2 : ℝ)^n) * exp ((√(r/n) * (∑ i, a i * bit (z i))) * h) *
    ∏ i, kernel u β (z i)

theorem linearized_eq (a : Fin n → ℝ) (r u β h : ℝ) :
    linearized a r u β h =
      ∏ i, avg u (fun w => cosh (√(r/n) * a i * h + β*w)) := by
  simp_rw [← shifted_avg]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,
    mul_sum,sum_mul]
  congr 3
  exact sum_congr rfl fun _ _ => by ring

theorem linearized_upper (a : Fin n → ℝ) (r β h : ℝ) (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) :
    linearized a r u β h ≤
      exp (∑ i, ((√(r/n) * a i * h)^2/2 +
        |√(r/n) * a i * h| * |β| * first u + β^2 * second u/2)) := by
  rw [linearized_eq,exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => avg_nonneg hu hu' _ _) (fun _ _ => avg_bound hu hu' _ _)

end GraphClustering.LoadingPath
end
