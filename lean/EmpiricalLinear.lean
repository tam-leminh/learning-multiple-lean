module

public import EmpiricalJoint

/-! First-order expansion of the joint contribution from one common neighbour. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
variable {i j : Fin n} {x : Fin n → Label ℓ} {u v : Label ℓ}
variable {D : ℝ}


theorem star_expansion (h : Valid η τ R) (n : ℕ) (u v : Label ℓ) (s t : ℂ) :
    star η τ n u v s t = 1 + (η.2 u.1*(s-1)+η.2 v.1*(t-1))/n +
      (∑ w, labelWeight η w * (link η τ n u w * link η τ n v w):ℝ) * ((s-1)*(t-1)) := by
  have h₁ : (∑ w, (labelWeight η w:ℂ)) = 1 := by exact_mod_cast h.mass
  have h₂ (a : Label ℓ) :
      (∑ w, (labelWeight η w:ℂ) * link η τ n a w) = (η.2 a.1:ℂ)/n := by
    exact_mod_cast h.average n a
  rw [star,add_div,mul_div_right_comm,mul_div_right_comm (η.2 v.1:ℂ),← h₂,← h₂]
  push_cast
  conv_rhs => lhs; lhs; rw [← h₁]
  rw [sum_mul,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  unfold trial
  ring

theorem pair_prob_bound (h : Valid η τ R) (n : ℕ) (u v : Label ℓ) :
    let p := ∑ w, labelWeight η w * (link η τ n u w * link η τ n v w)
    0 ≤ p ∧ p ≤ (R/n)^2 := by
  refine ⟨sum_nonneg fun w _ => mul_nonneg (h.nonneg w)
      (mul_nonneg (h.prob n u w).1 (h.prob n v w).1),?_⟩
  have hr := zero_le_one.trans h.big
  calc
    _ ≤ ∑ w, labelWeight η w * (R/n)^2 := by
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (h.nonneg _)
      rw [sq]
      exact mul_le_mul (h.prob _ _ _).2 (h.prob _ _ _).2 (h.prob _ _ _).1 (by positivity)
    _ = _ := by rw [← sum_mul,h.mass,one_mul]

def linear (η : Param ℓ) (u v : Label ℓ) (s t : ℂ) :=
  (η.2 u.1:ℂ)*(s-1)+η.2 v.1*(t-1)

theorem ball_bound (hs : ‖s‖ ≤ 2) : ‖s-1‖ ≤ 3 :=
  (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

theorem linear_norm (h : Valid η τ R) (u v : Label ℓ) (hs : ‖s‖ ≤ 2) (ht : ‖t‖ ≤ 2) :
    ‖linear η u v s t‖ ≤ 6*R := by
  have hh (i : Fin ℓ) (z : ℂ) (hz : ‖z‖ ≤ 2) : ‖(η.2 i:ℂ)*(z-1)‖ ≤ R*3 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.rate i).1]
    exact mul_le_mul (h.rate i).2 (ball_bound hz) (norm_nonneg _) (zero_le_one.trans h.big)
  exact (norm_add_le _ _).trans (by linarith only [hh u.1 _ hs,hh v.1 _ ht])

theorem star_norm (h : Valid η τ R) (n : ℕ) (u v : Label ℓ) (hs : ‖s‖ ≤ 2) (ht : ‖t‖ ≤ 2) :
    ‖star η τ n u v s t - (1+linear η u v s t/n)‖ ≤ 9*(R/n)^2 := by
  rw [star_expansion h,linear,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pair_prob_bound h n u v).1,norm_mul]
  have hu := mul_le_mul (ball_bound hs) (ball_bound ht) (norm_nonneg _) (by norm_num)
  exact (mul_le_mul (pair_prob_bound h n u v).2 hu (by positivity) (sq_nonneg _)).trans_eq
    (by ring)

theorem direct_norm (h : Valid η τ R) (n : ℕ) (u v : Label ℓ) (hs : ‖s‖ ≤ 2) (ht : ‖t‖ ≤ 2) :
    ‖trial (link η τ n u v) (s*t) - 1‖ ≤ 5*(R/n) := by
  rw [trial,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (h.prob n u v).1,mul_comm (5:ℝ)]
  have hh : ‖s*t-1‖ ≤ 5 := (norm_sub_le _ _).trans (by
    rw [norm_mul,norm_one]
    linarith [mul_le_mul hs ht (norm_nonneg t) (by norm_num)])
  exact mul_le_mul (h.prob n u v).2 hh (norm_nonneg _)
    (div_nonneg (zero_le_one.trans h.big) (by positivity))

end GraphClustering.Empirical
end
