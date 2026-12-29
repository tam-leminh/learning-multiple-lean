module

public import LoadMixtureTilt

/-! Finite changes of basis in the three-point loading likelihood. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open PairCount

variable {n : ℕ}

abbrev Table (n : ℕ) := Fin n → Fin 3 → ℝ

def delta (j b : Fin 3) : ℝ := (if j = b then 1 else 0) -
  (if j ≠ 0 ∧ b = 0 then 1 else 0)

def basis (r b : Atoms n) := ∏ i, delta (r i) (b i)
def weights (a : Table n) (b : Atoms n) := ∏ i, a i (b i)

theorem weights_total {a : Table n} (ha : ∀ i, ∑ j, a i j = 1) :
    ∑ b, weights a b = 1 := product_total (w := a) ha

theorem weights_nonneg {a : Table n} (ha : ∀ i j, 0 ≤ a i j) (b : Atoms n) :
    0 ≤ weights a b := prod_nonneg fun _ _ => ha _ _

private theorem single_change {v : Fin 3 → ℝ} (hv : ∑ j, v j = 1) (b : Fin 3) :
    ∑ j, active v j * delta j b = v b := by
  rw [Fin.sum_univ_three] at hv
  fin_cases b <;> norm_num [Fin.sum_univ_three,active,delta]
  linarith

theorem weights_change {a : Table n} (ha : ∀ i, ∑ j, a i j = 1) (b : Atoms n) :
    ∑ r, coeffs a r * basis r b = weights a b := by
  simp only [coeffs,basis,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Fin 3)
    (fun i j => active (a i) j * delta j (b i))]
  exact prod_congr rfl fun i _ => single_change (ha i) (b i)

theorem sum_change {a : Table n} (ha : ∀ i, ∑ j, a i j = 1) (f : Atoms n → ℝ) :
    ∑ b, weights a b * f b = ∑ r, coeffs a r * ∑ b, basis r b * f b := by
  simp only [← weights_change ha,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

def interaction (β : ℝ) (z : Bool) (b c : Fin 3) : ℝ :=
  exp (β * bit z * √(b.val:ℝ) * √(c.val:ℝ))

def signsGram (T : Edge n → ℝ) (β : ℝ) (b c : Atoms n) : ℝ :=
  ∑ z : Spins n, fair n * spinProd T z * ∏ i, interaction β (z i) (b i) (c i)

/-- The bilinear form for one pair of coefficient vectors. -/
def gram {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (a b : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * b j * K i j

theorem gram_signs (T : Edge n → ℝ) (β : ℝ) (a b : Table n) :
    gram (signsGram T β) (weights a) (weights b) =
      ∑ z : Spins n, fair n * spinProd T z *
        ∏ i, ∑ j, ∑ k, a i j * b i k * interaction β (z i) j k := by
  unfold gram signsGram
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_sum (κ := fun _ => Fin 3) (fun i j =>
    ∑ k, a i j * b i k * interaction β (z i) j k),mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum (κ := fun _ => Fin 3)
    (fun i k => a i (t i) * b i k * interaction β (z i) (t i) k),mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [weights,prod_mul_distrib]
  ring

theorem gram_bound {ℓ : ℕ} {P : Population ℓ} {K u : ℝ} (h : Sparse P n K)
    (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (x : Types ℓ n) (β : ℝ) :
    gram (signsGram (boost P x) β) (weights (fun _ => inflated u))
      (weights (fun _ => inflated u)) ≤
    graphCost K * signKernel (P.a ∘ x) (P.D * P.τ^2) u β := by
  rw [gram_signs,signKernel,mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hprod : 0 ≤ ∏ i, ∑ j, ∑ k, inflated u j * inflated u k * interaction β (z i) j k :=
    prod_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (inflated_nonneg hu hu' _) (inflated_nonneg hu hu' _))
        (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.spin_le x z) (fair_pos n).le) hprod).trans_eq
  rw [mul_left_comm (fair n),mul_assoc]
  rfl

end GraphClustering.LoadingPath
end
