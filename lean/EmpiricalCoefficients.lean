module

public import EmpiricalApprox

/-! Extract degree probabilities with bounded multipliers of each centre label. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
variable {i j : Fin n} {x : Fin n → Label ℓ} {u v : Label ℓ}
variable {f g : Label ℓ → ℝ} {k l : ℕ}
open GraphClustering.Path


theorem base_abs (h : Valid η τ R) (hf : ∀ u, |f u| ≤ 8) (hg : ∀ u, |g u| ≤ 8) :
    ∑ p, |base η f g p| ≤ 64 := by
  rw [Fintype.sum_prod_type]
  have hv (u v : Label ℓ) :
      |base η f g (u,v)| ≤ labelWeight η u * labelWeight η v * 64 := by
    simp only [base,abs_mul,abs_of_nonneg (h.nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hf u) (hg v) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
      (mul_nonneg (h.nonneg _) (h.nonneg _))
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => hv u v).trans_eq ?_
  simp only [← sum_mul,← mul_sum,h.mass,one_mul,mul_one]

def pairBudget (R : ℝ) (n : ℕ) := 64 * (budget R / n)

theorem pgf_approx (h : Valid η τ R) (hn : 12*R ≤ n) (hi : i ≠ j)
    (hf : ∀ u, |f u| ≤ 8) (hg : ∀ u, |g u| ≤ 8) (hs : ‖s‖ ≤ 2) (ht : ‖t‖ ≤ 2) :
    ‖(∑ y : Outcome n ℓ, world η τ i j f g y * s^(degree y.2 i)*t^(degree y.2 j)) -
      ∑ p : Label ℓ × Label ℓ, base η f g p * poisson (η.2 p.1.1) s * poisson (η.2 p.2.1) t‖ ≤
        pairBudget R n := by
  have hb := budget_pos h.big
  rw [pgf η τ hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (base_abs h hf hg)
    (show 0 ≤ budget R/n by positivity))
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [mul_assoc (base η f g p:ℂ),← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pair_error h hn _ _ hs ht) (abs_nonneg _)

def target (η : Param ℓ) (f : Label ℓ → ℝ) (k : ℕ) :=
  ∑ u, labelWeight η u * f u * phi (η.2 u.1) k

def term (f : Label ℓ → ℝ) (k : ℕ) (y : Outcome n ℓ) (i : Fin n) :=
  f (y.1 i) * hit k (degree y.2 i)

theorem pair_coeff (h : Valid η τ R) (hn : 12*R ≤ n) (hi : i ≠ j)
    (hf : ∀ u, |f u| ≤ 8) (hg : ∀ u, |g u| ≤ 8) (k l : ℕ) :
    |(∑ y : Outcome n ℓ, weight η τ y * (term f k y i * term g l y j)) -
      target η f k * target η g l| ≤ pairBudget R n/2^l/2^k := by
  have hu := extract_two (C := pairBudget R n) (fun y : Outcome n ℓ => degree y.2 i)
    (fun y : Outcome n ℓ => degree y.2 j) (fun p : Label ℓ × Label ℓ => η.2 p.1.1) (fun p : Label ℓ × Label ℓ => η.2 p.2.1)
    (world η τ i j f g) (base η f g) (fun _ _ hs ht => pgf_approx h hn hi hf hg hs.le ht.le) k l
  refine le_trans (le_of_eq ?_) hu
  apply congrArg abs
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun y _ => ?_
    unfold world term
    ring
  · rw [target,target,sum_mul_sum,Fintype.sum_prod_type (α₁ := Label ℓ)]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    unfold base
    dsimp
    ring

theorem single_coeff_of_ne (h : Valid η τ R) (hn : 12*R ≤ n) (hi : i ≠ j)
    (hf : ∀ u, |f u| ≤ 8) (k : ℕ) :
    |(∑ y : Outcome n ℓ, weight η τ y * term f k y i) - target η f k| ≤
      pairBudget R n/2^k := by
  have hu := extract_one (fun y : Outcome n ℓ => degree y.2 i)
    (fun p : Label ℓ × Label ℓ => η.2 p.1.1) (world η τ i j f 1) (base η f 1)
    (C := pairBudget R n) (fun z hz => by
      have hx := pgf_approx h hn hi hf (g := 1) (by intro; norm_num)
        hz.le (show ‖(1:ℂ)‖ ≤ 2 by norm_num)
      simpa only [one_pow,mul_one,poisson,sub_self,mul_zero,Complex.exp_zero] using hx) k
  refine le_trans (le_of_eq ?_) hu
  apply congrArg abs
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun y _ => ?_
    simp [world,term,mul_assoc]
  · rw [target,Fintype.sum_prod_type (α₁ := Label ℓ)]
    refine sum_congr rfl fun u _ => ?_
    simp only [base,Pi.one_apply,mul_one,← sum_mul,← mul_sum,h.mass]

theorem single_coeff (h : Valid η τ R) (hn : 12*R ≤ n)
    (hf : ∀ u, |f u| ≤ 8) (i : Fin n) (k : ℕ) :
    |(∑ y : Outcome n ℓ, weight η τ y * term f k y i) - target η f k| ≤
      pairBudget R n/2^k := by
  have hn' : 1 < n := by exact_mod_cast (show (1:ℝ) < n by linarith [h.big])
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  obtain ⟨j,hj⟩ := exists_ne i
  exact single_coeff_of_ne h hn hj.symm hf _

end GraphClustering.Empirical
end
