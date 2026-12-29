module

public import PressurePaperPairLaw

/-! The product-sign marginal of the interaction-weighted uniform colour law. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Paper

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

variable {ω₀ : ℝ}

def paint (s i : Bool) : Color := (i,if s then i else !i)

theorem spin_paint (s i : Bool) : spin (paint s i) = bit s := by
  cases s <;> cases i <;> norm_num [paint,spin,bit]

def paintEquiv : Color ≃ Color where
  toFun c := paint c.1 c.2
  invFun c := (c.1 == c.2,c.1)
  left_inv c := by rcases c with ⟨_|_,_|_⟩ <;> rfl
  right_inv c := by rcases c with ⟨_|_,_|_⟩ <;> rfl

def productMass (τ σ : ℝ) (s t : Bool) :=
  ∑ i, ∑ j, Original.law τ σ 0 (paint s i,paint t j)

theorem productMass_eq (τ σ : ℝ) (s t : Bool) :
    productMass τ σ s t = (1 + τ*σ*bit s*bit t)/4 := by
  cases s <;> cases t <;>
    simp [productMass,Original.law,interaction,paint,factor,edge,bit] <;> ring

theorem sum_paint (f : Color → ℝ) :
    (∑ j, f j) = ∑ s, ∑ i, f (paint s i) := by
  rw [← Equiv.sum_comp paintEquiv f,Fintype.sum_prod_type]
  rfl

theorem product_test (τ σ : ℝ) (F : ℝ → ℝ → ℝ) :
    (∑ e, Original.law τ σ 0 e * F (spin e.1) (spin e.2)) =
      ∑ s, ∑ t, productMass τ σ s t * F (bit s) (bit t) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_paint,spin_paint,productMass,sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

theorem weighted_products (τ σ : ℝ) :
    (∑ e, Original.law τ σ 0 e) = 1 ∧
    (∑ e, Original.law τ σ 0 e * spin e.1) = 0 ∧
    (∑ e, Original.law τ σ 0 e * spin e.2) = 0 ∧
    (∑ e, Original.law τ σ 0 e * (spin e.1 * spin e.2)) = τ*σ := by
  have h := product_test τ σ (fun _ _ => 1)
  simp only [mul_one] at h
  rw [h,product_test τ σ (fun x _ => x),product_test τ σ (fun _ y => y),
    product_test τ σ (fun x y => x*y)]
  refine ⟨?_,?_,?_,?_⟩ <;> simp [productMass_eq,bit] <;> ring

theorem tilted_total {t : ℝ} (hp : 0 < τ*σ) :
    ∑ e, Original.law τ σ t e = 1 := by
  have he (e : Color × Color) : Original.law τ σ t e =
      (Original.law τ σ 0 e +
       t * (Original.law τ σ 0 e * spin e.1) +
       t * (Original.law τ σ 0 e * spin e.2) +
       t^2 * (Original.law τ σ 0 e * (spin e.1 * spin e.2))) / (1+τ*σ*t^2) := by
    simp [Original.law,factor]
    ring
  obtain ⟨h,h₁,h₂,h₃⟩ := weighted_products τ σ
  simp only [he,← sum_div,sum_add_distrib,← mul_sum,h,h₁,h₂,h₃]
  have hn : 0 < 1+τ*σ*t^2 := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hp.le (sq_nonneg _))
  rw [div_eq_iff hn.ne']
  ring

end GraphClustering.PairCount.Paper
end
