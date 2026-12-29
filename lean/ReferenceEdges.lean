module

public import ReferenceFactor

/-! The ordered edge intensity and the terms omitted from the nonedge product. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}
open GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Empirical
variable {P Q : Population ℓ} {x : Fin n → Label ℓ} {τ K L B : ℝ}


theorem sum_all (P : Population ℓ) (x : Fin n → Label ℓ) :
    (∑ e : Edge n, Empirical.link P.η P.τ n (x e.1) (x e.2)) =
      (rateSum P.η x ^ 2 + P.τ * signalSum P x ^ 2) / (P.D * n) := by
  rw [rateSum,signalSum,sq,sq,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
    sum_div,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,sum_mul,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [Empirical.link,P.mean_eq,interaction_eq,edge,rates,rates]
  ring

theorem half_sum (P : Population ℓ) (x : Fin n → Label ℓ) :
    2 * ∑ e, edgeRate P.η P.τ x e =
      (rateSum P.η x ^ 2 + P.τ * signalSum P x ^ 2) / (P.D * n)
        - ∑ i, Empirical.link P.η P.τ n (x i) (x i) := by
  let f (e : Edge n) := edgeRate P.η P.τ x e
  have h := (Equiv.prodComm (Fin n) (Fin n)).sum_comp f
  rw [eq_sub_iff_add_eq,← sum_all,two_mul]
  conv_lhs => lhs; rhs; rw [← h]
  rw [← sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fintype.sum_ite_eq i (fun j => Empirical.link P.η P.τ n (x i) (x j)),← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change edgeRate P.η P.τ x (i,j) + edgeRate P.η P.τ x (j,i) + _ = _
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [edgeRate,hij,hij.ne,hij.not_gt,Empirical.link]
  · simp [edgeRate]
  · simp only [edgeRate,hji,hji.ne',hji.not_gt,ite_false,ite_true,zero_add,add_zero]
    exact link_symm _ _ _ _ _

def omitted (P : Population ℓ) (x : Fin n → Label ℓ) (g : Graph n) (e : Edge n) :=
  if g e then 0 else edgeRate P.η P.τ x e

theorem omitted_sum (P : Population ℓ) (x : Fin n → Label ℓ) (g : Graph n) :
    ∑ e, omitted P x g e = ∑ e, edgeRate P.η P.τ x e -
      ∑ e : Present g, edgeRate P.η P.τ x e.1 := by
  have hu : ∀ e : Edge n, e ∈ univ.filter (fun e => g e = true) ↔ g e = true := by simp
  rw [← sum_subtype _ hu (edgeRate P.η P.τ x),sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold omitted
  split <;> simp

theorem absent_exp (h : Regime P n R) (x : Fin n → Label ℓ) (g : Graph n) :
    exp (rateSum P.η x) * absent P.η P.τ x g ≤ exp (rateSum P.η x - ∑ e, omitted P x g e) := by
  rw [sub_eq_add_neg,exp_add,← sum_neg_distrib,exp_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun e _ => ?_) (fun e _ => ?_)) (exp_pos _).le
  · split <;> linarith [(h.edge x e).2]
  · unfold omitted
    cases g e <;> simp
    linarith [add_one_le_exp (-edgeRate P.η P.τ x e)]

theorem diagonal (h : Regime P n R) (x : Fin n → Label ℓ) :
    ∑ i, Empirical.link P.η P.τ n (x i) (x i) ≤ R := by
  refine le_trans (sum_le_sum (fun i _ => (h.valid.prob n (x i) (x i)).2)) ?_
  have hn := h.pos
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem present_cost (h : Regime P n R) (hg : Path.Upper g)
    (hL : (count g:ℝ) ≤ L*n) (x : Fin n → Label ℓ) :
    ∑ e : Present g, edgeRate P.η P.τ x e.1 ≤ L*R := by
  have hr := zero_lt_one.trans_le h.valid.big
  have hn := h.pos
  refine le_trans (b := ∑ _ : Present g, R/n) (sum_le_sum fun e _ => ?_) ?_
  · rw [edgeRate,ite_eq_left (upper_edge hg e)]
    exact (h.valid.prob n _ _).2
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ R/n)).trans_eq (by field_simp)

end GraphClustering.Reference
end
