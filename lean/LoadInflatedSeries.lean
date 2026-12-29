module

public import LoadInflatedMoments
public import PressureSeries

/-! The Gaussian even and odd generating functions dominate both inflated product series. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.LoadingPath

open PairCount

variable {n p : ℕ} {u r A ν β x y : ℝ}

def coeff (u β : ℝ) (l : ℕ) := β^l / l.factorial * moment u l

theorem coeff_nonneg (u : ℝ) (hβ : 0 ≤ β) (l : ℕ) : 0 ≤ coeff u β l :=
  mul_nonneg (by positivity) (moment_nonneg _ _)

theorem coeff_step (hβ : 0 ≤ β) {l j : ℕ} {a : ℝ}
    (hl : moment u (l+2) * (2*((j:ℝ)+1)) ≤
      ((l:ℝ)+1)*(l+2) * second u * moment u l)
    (he : coeff u β l ≤ a * ((β^2 * second u / 2)^j / j.factorial)) :
    coeff u β (l+2) ≤ a * ((β^2 * second u / 2)^(j+1) / (j+1).factorial) := by
  let t := β^2 * second u / 2
  have hq : 0 ≤ second u := sq_nonneg _
  have h : coeff u β (l+2) ≤ coeff u β l * (t/(j+1)) := by
    unfold coeff t
    rw [pow_add,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    field_simp
    convert mul_le_mul_of_nonneg_left hl
      (show 0 ≤ β^l * β^2 by positivity) using 1 <;> ring
  exact h.trans ((mul_le_mul_of_nonneg_right he (show 0 ≤ t/(j+1) by unfold t; positivity)).trans_eq
    (by unfold t; rw [pow_succ _ j,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]; field_simp))

theorem even_coeff (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (hβ : 0 ≤ β) (j : ℕ) :
    coeff u β (2*j) ≤ (β^2 * second u / 2)^j / j.factorial := by
  induction j with
  | zero => norm_num [coeff,moment_zero]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+2 by omega]
    have hh := moment_next hu hu' (2*j) (by omega)
    have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*((j:ℝ)+1) by positivity)
    convert coeff_step (j := j) (a := 1) (l := 2*j) hβ ?_ (by simpa using ih) using 1
    · rw [one_mul]
    convert he using 1
    push_cast
    ring

theorem odd_coeff (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (hβ : 0 ≤ β) (j : ℕ) :
    coeff u β (2*j+1) ≤ β * first u * ((β^2 * second u / 2)^j / j.factorial) := by
  induction j with
  | zero => norm_num [coeff,moment_one]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    refine coeff_step hβ ?_ ih
    have hh : moment u (2*j+1+2) ≤ (((2*j+1:ℕ):ℝ)+2) * second u * moment u (2*j+1) := by
      by_cases hj : 2*j+1 = 1
      · rw [hj]
        exact (moment_three u).trans (mul_le_mul_of_nonneg_right
          (by norm_num; linarith [second_ge hu]) (moment_nonneg _ _))
      exact (moment_next hu hu' _ hj).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (moment_nonneg _ _))
    convert mul_le_mul_of_nonneg_right hh
      (show 0 ≤ 2*((j:ℝ)+1) by positivity) using 1
    push_cast
    ring

theorem sum_coeff (u β : ℝ) (l : ℕ → ℕ) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, HasSum (fun j => x^(l j) / (l j).factorial) (f x)) :
    HasSum (fun j => coeff u β (l j)) (avg u (fun w => f (β*w))) := by
  refine (hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun k _ =>
    (hf (β * W i k)).mul_left (inflated u i * inflated u k)).congr_fun ?_
  intro j
  unfold coeff moment avg
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  ring

theorem series_cosh (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (hβ : 0 ≤ β) :
    avg u (fun w => cosh (β*w)) ≤ exp (β^2 * second u / 2) := by
  rw [Real.exp_eq_exp_ℝ]
  refine hasSum_le ?_
    (sum_coeff u β (fun j => 2*j) cosh Real.hasSum_cosh)
    (NormedSpace.expSeries_div_hasSum_exp (β^2 * second u / 2))
  exact even_coeff hu hu' hβ

theorem series_sinh (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (hβ : 0 ≤ β) :
    avg u (fun w => sinh (β*w)) ≤ β * first u * exp (β^2 * second u / 2) := by
  rw [Real.exp_eq_exp_ℝ]
  refine hasSum_le ?_
    (sum_coeff u β (fun j => 2*j+1) sinh Real.hasSum_sinh)
    ((NormedSpace.expSeries_div_hasSum_exp (β^2 * second u / 2)).mul_left (β * first u))
  exact odd_coeff hu hu' hβ

end GraphClustering.LoadingPath
end
