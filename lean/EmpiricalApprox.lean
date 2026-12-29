module

public import EmpiricalLinear

/-! Poisson approximation on the whole closed bidisc. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
variable {i j : Fin n} {x : Fin n → Label ℓ} {u v : Label ℓ}
variable {D : ℝ}


theorem power_error {x y : ℂ} {M E : ℝ} (hM : 1 ≤ M) (hx : ‖x‖ ≤ M)
    (hy : ‖y‖ ≤ M) (he : ‖x-y‖ ≤ E) (m : ℕ) :
    ‖x^m-y^m‖ ≤ m*E*M^m := by
  have hp := zero_le_one.trans hM
  have hh := (norm_nonneg _).trans he
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x^(m+1)-y^(m+1) = (x^m-y^m)*x + y^m*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,pow_succ]
    have h₁ := mul_le_mul ih hx (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy m) he (norm_nonneg _)
      (by positivity)
    linarith only [h₁,h₂,le_mul_of_one_le_right (show 0 ≤ E*M^m by positivity) hM]

theorem triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖+‖z-y‖ := by
  simpa only [dist_eq_norm,dist_comm z y] using dist_triangle_right x z y

theorem near_exp {z X Y : ℂ} {a : ℝ} (ha : 0 ≤ a) (ha' : 12*a ≤ 1)
    (hz : ‖z‖ ≤ 6*a) (hx : ‖X-(1+z)‖ ≤ 9*a^2) (hy : ‖Y-1‖ ≤ 5*a) :
    ‖X-Complex.exp z‖ ≤ 45*a^2 ∧
    ‖X‖ ≤ exp (15*a) ∧ ‖Complex.exp z‖ ≤ exp (15*a) ∧
    ‖Y-Complex.exp z^2‖ ≤ 29*a := by
  refine ⟨?_,?_,?_,?_⟩
  · have hu := Complex.norm_exp_sub_one_sub_id_le (show ‖z‖ ≤ 1 by linarith)
    rw [sub_sub] at hu
    refine (triangle _ (1+z) _).trans ?_
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hz 2]
  · have ht := norm_add_le (1:ℂ) z
    rw [norm_one] at ht
    have hu := norm_le_norm_sub_add X (1+z)
    exact le_trans (by nlinarith) (Real.add_one_le_exp _)
  · exact (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by linarith))
  · rw [← Complex.exp_natCast_mul]
    have hv : ‖(↑(2:ℕ):ℂ)*z‖ ≤ 1 := by rw [norm_mul,Complex.norm_natCast]; norm_num; linarith
    have hu := Complex.norm_exp_sub_one_le hv
    refine (triangle _ 1 _).trans ?_
    rw [norm_mul,Complex.norm_natCast] at hu
    norm_num at hu ⊢
    linarith

theorem total_error {z X Y : ℂ} {a : ℝ} (ha : 0 ≤ a) (ha' : 12*a ≤ 1)
    (hz : ‖z‖ ≤ 6*a) (hx : ‖X-(1+z)‖ ≤ 9*a^2) (hy : ‖Y-1‖ ≤ 5*a)
    (hn : 2 ≤ n) :
    ‖Y*X^(n-2) - Complex.exp z^n‖ ≤ (29*a+n*(45*a^2))*exp (15*a)^n := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := near_exp ha ha' hz hx hy
  let M := exp (15*a)
  let m := n-2
  have hm : 2+m = n := Nat.add_sub_of_le hn
  have hM : 1 ≤ M := one_le_exp (by positivity)
  have hM' := zero_lt_one.trans_le hM
  have h₅ := power_error hM h₂ h₃ h₁ m
  have h₆ : ‖X^m‖ ≤ M^n := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h₂ m).trans
      (pow_le_pow_right₀ hM (Nat.sub_le n _))
  have he : Y*X^(n-2)-Complex.exp z^n =
      (Y-Complex.exp z^2)*X^m + Complex.exp z^2*(X^m-Complex.exp z^m) := by
    rw [show Complex.exp z ^ n = Complex.exp z^2 * Complex.exp z^m by rw [← pow_add,hm]]
    unfold m; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow (Complex.exp z),add_mul]
  refine add_le_add (mul_le_mul h₄ h₆ (norm_nonneg _) (by positivity)) ?_
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) h₅ (norm_nonneg _)
    (by positivity)).trans ?_
  rw [mul_left_comm,← pow_add,hm]
  have : m ≤ n := by omega
  gcongr

def budget (R : ℝ) := (29*R+45*R^2)*exp (15*R)

theorem budget_pos (hr : 1 ≤ R) : 0 < budget R := by
  have := zero_lt_one.trans_le hr
  unfold budget
  positivity

theorem pair_error (h : Valid η τ R) (hn : 12*R ≤ n)
    (u v : Label ℓ) (hs : ‖s‖ ≤ 2) (ht : ‖t‖ ≤ 2) :
    ‖pairGen η τ n u v s t - poisson (η.2 u.1) s * poisson (η.2 v.1) t‖ ≤ budget R/n := by
  have hr := zero_lt_one.trans_le h.big
  have hn' : 0 < (n:ℝ) := by linarith
  have hn₂ : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n by linarith [h.big])
  have ha : 12*(R/n) ≤ 1 := by rwa [← mul_div_assoc,div_le_one hn']
  have hz : ‖linear η u v s t/n‖ ≤ 6*(R/n) := by
    rw [norm_div,Complex.norm_natCast,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (linear_norm h _ _ hs ht) hn'.le
  have hu := total_error (by positivity) ha hz (star_norm h n u v hs ht)
    (direct_norm h n u v hs ht) hn₂
  have hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← Complex.exp_natCast_mul,mul_div_cancel₀ _ hn₀,← Real.exp_natCast_mul,
    show (n:ℝ)*(15*(R/n)) = 15*R by field_simp] at hu
  rw [pairGen,poisson,poisson,← Complex.exp_add]
  refine hu.trans_eq ?_
  unfold budget
  field_simp

end GraphClustering.Empirical
end
