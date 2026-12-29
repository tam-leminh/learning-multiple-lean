module

public import DegreeMass
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Coefficient bounds for finite generating functions and Poisson mixtures. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
variable {I J : Type} [Fintype I] [Fintype J]


def poisson (a : ℝ) (z : ℂ) := Complex.exp (a*(z-1))

theorem power_at_zero (d k : ℕ) :
    iteratedDeriv k (fun z : ℂ => z^d) 0 =
      (k.factorial:ℂ)*(if d = k then 1 else 0) := by
  rw [iteratedDeriv_pow]
  rcases lt_trichotomy d k with h | h | h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h,h.ne]
  · subst d
    simp [Nat.descFactorial_self]
  · simp [zero_pow (Nat.sub_pos_of_lt h).ne',h.ne']

theorem poisson_at_zero (a : ℝ) (k : ℕ) :
    iteratedDeriv k (poisson a) 0 = (k.factorial:ℂ)*phi a k := by
  have h : poisson a = fun z : ℂ => Complex.exp (-a) * Complex.exp (a*z) := by
    ext z
    rw [poisson,← Complex.exp_add]
    congr 1
    ring
  rw [h,iteratedDeriv_const_mul _ (by fun_prop),iteratedDeriv_cexp_const_mul,phi]
  simp only [mul_zero,Complex.exp_zero,mul_one]
  push_cast
  field_simp

theorem extract (d : I → ℕ) (a : J → ℝ) (u : I → ℂ) (v : J → ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 2 →
      ‖(∑ i, u i*z^(d i)) - ∑ j, v j*poisson (a j) z‖ ≤ C) (k : ℕ) :
    ‖(∑ i, u i*(if d i = k then 1 else 0)) - ∑ j, v j*phi (a j) k‖ ≤ C/2^k := by
  let F (z : ℂ) := (∑ i, u i*z^(d i)) - ∑ j, v j*poisson (a j) z
  have hf : Differentiable ℂ F := by unfold F poisson; fun_prop
  have hu := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) k (by norm_num : (0:ℝ) < 2) (hf.diffContOnCl) (C := C)
      (fun z hz => h z (by simpa using mem_sphere_iff_norm.mp hz))
  have hh : iteratedDeriv k F 0 =
      (k.factorial:ℂ)*((∑ i, u i*(if d i = k then 1 else 0)) -
        ∑ j, v j*phi (a j) k) := by
    unfold F
    rw [iteratedDeriv_fun_sub (by fun_prop) (by unfold poisson; fun_prop),
      iteratedDeriv_fun_sum (by intros; fun_prop),
      iteratedDeriv_fun_sum (by intros; unfold poisson; fun_prop),
      mul_sub,mul_sum,mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [iteratedDeriv_const_mul _ (by fun_prop),power_at_zero,mul_left_comm]
    · refine sum_congr rfl fun j _ => ?_
      rw [iteratedDeriv_const_mul _ (by unfold poisson; fun_prop),poisson_at_zero,mul_left_comm]
  rw [hh,norm_mul,Complex.norm_natCast,mul_div_assoc] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

def hit (k j : ℕ) : ℝ := if j = k then 1 else 0

theorem extract_two (d e : I → ℕ) (a b : J → ℝ) (u : I → ℝ) (v : J → ℝ)
    (h : ∀ z w : ℂ, ‖z‖ = 2 → ‖w‖ = 2 →
      ‖(∑ i, u i*z^(d i)*w^(e i)) - ∑ j, v j*poisson (a j) z*poisson (b j) w‖ ≤ C)
    (k l : ℕ) :
    |(∑ i, u i*hit k (d i)*hit l (e i)) - ∑ j, v j*phi (a j) k*phi (b j) l| ≤
      C/2^l/2^k := by
  have hu (z : ℂ) (hz : ‖z‖ = 2) :=
    extract e b (fun i => u i*z^(d i)) (fun j => v j*poisson (a j) z)
      (fun w hw => h z w hz hw) l
  have ht := extract d a (fun i => (↑(u i*hit l (e i)):ℂ))
    (fun j => (↑(v j*phi (b j) l):ℂ)) (C := C/2^l) (by
      intro z hz
      simp only [Complex.ofReal_mul,mul_right_comm _ (_ : ℂ) (z^_),mul_right_comm _ _
        (poisson _ _)]
      simpa only [hit,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
        using hu z hz) k
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simp only [Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,
    mul_right_comm _ (↑(hit k _):ℂ) (↑(hit l _):ℂ),
    mul_right_comm _ (↑(phi _ k):ℂ) (↑(phi _ l):ℂ)]
  simpa only [hit,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    Complex.ofReal_mul] using ht

theorem extract_one (d : I → ℕ) (a : J → ℝ) (u : I → ℝ) (v : J → ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 2 →
      ‖(∑ i, u i*z^(d i)) - ∑ j, v j*poisson (a j) z‖ ≤ C) (k : ℕ) :
    |(∑ i, u i*hit k (d i)) - ∑ j, v j*phi (a j) k| ≤ C/2^k := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simpa only [hit,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,
    apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
    using extract d a (fun i => u i) (fun j => v j) h k

end GraphClustering.Empirical
end
