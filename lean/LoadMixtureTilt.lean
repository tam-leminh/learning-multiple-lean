module

public import LoadMixtureGraph

/-! A uniform rank-one majorant for the graph part of the mixed second moment. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open PairCount

variable {ℓ n : ℕ} {P : Population ℓ} {K : ℝ}

def graphCost (K : ℝ) := exp (2*K^2)

theorem graphCost_pos (K : ℝ) : 0 < graphCost K := exp_pos _

private theorem upper_triangle (a : Fin n → ℝ) :
    (∑ e : Edge n, if e.1 < e.2 then a e.1 * a e.2 else 0) ≤ (∑ i, a i)^2/2 := by
  let f (e : Edge n) := if e.1 < e.2 then a e.1 * a e.2 else 0
  have hs := Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) f
  have h : (∑ e, f e) + (∑ e, f (Equiv.prodComm (Fin n) (Fin n) e)) ≤
      ∑ e : Edge n, a e.1 * a e.2 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rcases e with ⟨i,j⟩
    rcases lt_trichotomy i j with h | h | h
    · simp [f,h,h.not_gt]
    · subst j
      simp [f,mul_self_nonneg]
    · simp [f,h,h.not_gt,mul_comm]
  have heq : (∑ e : Edge n, a e.1 * a e.2) = (∑ i, a i)^2 := by
    rw [Fintype.sum_prod_type,sq,sum_mul_sum]
  rw [hs,heq] at h
  change (∑ e, f e) ≤ _
  linarith only [h]

private theorem Sparse.boost_upper (h : Sparse P n K) (x : Types ℓ n)
    (z : Spins n) (e : Edge n) :
    boost P x e * bit (z e.1) * bit (z e.2) ≤
      2*(K/n)^2 + P.τ^2 * rates P x e * bit (z e.1) * bit (z e.2) := by
  obtain ⟨h0,hk,h1⟩ := h.range x e
  have hpos : 0 < 1 - rates P x e := by linarith
  have ht : P.τ^2 ≤ 1 := by
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) P.interaction.le (n := 2)
  have hc : boost P x e - P.τ^2*rates P x e = P.τ^2 * rates P x e ^ 2 / (1-rates P x e) := by
    rw [boost]; field_simp; ring
  have hle : P.τ^2 * rates P x e ^ 2 / (1-rates P x e) ≤ 2*(K/n)^2 := by
    apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ 1*(K/n)^2 := mul_le_mul ht (pow_le_pow_left₀ h0 hk 2) (sq_nonneg _) zero_le_one
      _ = 2*(K/n)^2*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← sub_le_iff_le_add,← sub_mul,← sub_mul,hc]
  exact (le_abs_self _).trans (by
    rw [abs_mul,abs_mul,abs_bit,abs_bit,mul_one,mul_one,abs_of_nonneg (by positivity)]
    exact hle)

theorem Sparse.spin_le (h : Sparse P n K) (x : Types ℓ n) (z : Spins n) :
    spinProd (boost P x) z ≤ graphCost K * tilt (P.a ∘ x) (P.D * P.τ^2) z := by
  let a := fun i => P.a (x i) * bit (z i)
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have hd := P.degree_pos
  have he (e : Edge n) :
      P.τ^2 * rates P x e * bit (z e.1) * bit (z e.2) =
        P.D * P.τ^2 / n * (if e.1 < e.2 then a e.1 * a e.2 else 0) := by
    unfold rates a
    split <;> ring
  have hp : (∑ e : Edge n, 2*(K/(n:ℝ))^2) = 2 * K^2 := by
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    field_simp
  have hub := sum_le_sum (s := univ) (fun e _ => h.boost_upper x z e)
  simp_rw [he, sum_add_distrib,hp,← mul_sum] at hub
  calc
    _ ≤ ∏ e, exp (boost P x e * bit (z e.1) * bit (z e.2)) := by
      refine prod_le_prod₀ (fun e _ => ?_) (fun e _ => by rw [add_comm]; exact add_one_le_exp _)
      have hb := h.boost_nonneg x e
      have hu : boost P x e ≤ 1 := by
        apply (div_le_iff₀ (by linarith [(h.range x e).2.2] : 0 < 1 - rates P x e)).mpr
        have ht : P.τ^2 ≤ 1 := by
          simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) P.interaction.le (n := 2)
        exact (mul_le_of_le_one_left (h.range x e).1 ht).trans (by linarith [(h.range x e).2.2])
      have ha : |boost P x e * bit (z e.1) * bit (z e.2)| ≤ 1 := by
        simpa only [abs_mul,abs_bit,mul_one,abs_of_nonneg hb] using hu
      linarith [(abs_le.mp ha).1]
    _ ≤ _ := by
      rw [← Real.exp_sum,graphCost,tilt,← exp_add,exp_le_exp]
      refine hub.trans (add_le_add_right ?_ _)
      refine (mul_le_mul_of_nonneg_left (upper_triangle a) (by positivity :
        0 ≤ P.D * P.τ^2 / n)).trans_eq ?_
      simp only [a,Function.comp_apply]
      ring

end GraphClustering.LoadingPath
end
