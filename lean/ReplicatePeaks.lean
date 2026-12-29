module

public import ReplicateTerms

/-! Control of the envelope product by the largest angle, including every remainder term. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l Δ C c R u L d z : ℝ} {y : Fin m → ℝ}
variable {b B : ℝ} {t : Design b B}

theorem prod_ex {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, ex (f i)) = ex (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ex]
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,ex_mul]

def growth (l C : ℝ) (n : ℕ) := max (l-1) 0 / 2 + C/√n
def totalGrowth (l C : ℝ) (m n p : ℕ) := m * growth l C n * p

theorem growth_nonneg (l : ℝ) (hC : 0 ≤ C) (n : ℕ) : 0 ≤ growth l C n := by
  unfold growth
  positivity

def ceiling (l Δ C c : ℝ) (n p : ℕ) (y : ℝ) := max (exponent l Δ C c n p y) (-c*n)

theorem quad_le (l Δ C : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    quadratic l Δ C c n ≤ growth l C n := by
  unfold quadratic growth
  linarith only [le_max_left (l-1) (0:ℝ),mul_nonneg hc (sq_nonneg Δ)]

theorem product_ceiling (hC : 0 ≤ C)
    (h : ∑ i, ceiling l Δ C c n p (y i) ≤ u) :
    (∏ i, envelope l Δ C c n p (y i)) ≤ ENNReal.ofReal ((2*C)^m) * ex u := by
  refine le_trans (Finset.prod_le_prod (g := fun i =>
    ENNReal.ofReal (2*C) * ex (ceiling l Δ C c n p (y i))) (fun i _ =>
      env_upper hC (le_max_left _ _) (le_max_right _ _))) ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_ex,
    ENNReal.ofReal_pow (by positivity)]
  exact mul_le_mul_right (ex_mono h) _

theorem ceiling_le (hC : 0 ≤ C) (hc : 0 ≤ c) {v : ℝ} (hv : v^2 ≤ d) :
    ceiling l Δ C c n p v ≤ growth l C n * d := by
  have hg := growth_nonneg l hC n
  have hd := (sq_nonneg _).trans hv
  exact max_le (exponent_le.trans (mul_le_mul (quad_le _ _ _ hc _) hv (sq_nonneg _) hg))
    ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Nat.cast_nonneg _)).trans
      (mul_nonneg hg hd))


variable [NeZero m]

def Inside (p : ℕ) (y : Fin m → ℝ) := ∀ i, y i ∈ Set.Icc 0 (√p)

theorem maxCos_le (hp : 0 < p) : maxCos p y ≤ z ↔ ∀ i, y i ≤ √p*z := by
  rw [maxCos,div_le_iff₀ (by positivity),mul_comm,peak_le]

theorem product_growth (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 ≤ c) (hy : Inside p y)
    (hz : maxCos p y ≤ z) :
    (∏ i, envelope l Δ C c n p (y i)) ≤
      ENNReal.ofReal ((2*C)^m) * ex (totalGrowth l C m n p * z^2) := by
  apply product_ceiling hC
  have ht (i : Fin m) : y i ^ 2 ≤ p * z^2 := by
    have h := pow_le_pow_left₀ (hy i).1 ((maxCos_le hp).mp hz i) 2
    rwa [mul_pow,Real.sq_sqrt (by positivity)] at h
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => ceiling_le hC hc (ht i)) ?_
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,totalGrowth]
  exact le_of_eq (by ring)

theorem fourth_drop (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 ≤ c) (hr : 0 ≤ R)
    {v : ℝ} (h : v ∈ Set.Icc 0 (√p)) (hv : √p*R ≤ v)
    (hd : d ≤ p * R^4/4) (hd' : d ≤ c*n) :
    ceiling l Δ C c n p v ≤ growth l C n * p - d := by
  have hg := growth_nonneg l hC n
  have he := pow_le_pow_left₀ h.1 h.2 2
  rw [Real.sq_sqrt (by positivity)] at he
  have hx : d ≤ v^4/(4*p) := by
    have ha := pow_le_pow_left₀ (show 0 ≤ √(p:ℝ)*R by positivity) hv 4
    rw [mul_pow,show (√(p:ℝ))^4 = (p:ℝ)^2 by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]] at ha
    refine hd.trans ((le_div_iff₀ (by positivity)).mpr (le_trans ?_ ha))
    exact le_of_eq (by ring)
  refine max_le (sub_le_sub (mul_le_mul (quad_le _ _ _ hc _) he (sq_nonneg _) hg) hx) ?_
  linarith only [hd',mul_nonneg hg (Nat.cast_nonneg p)]

theorem high_growth (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 ≤ c) (hy : Inside p y)
    (hr : 0 ≤ R) (hz : R < maxCos p y)
    (hd : totalGrowth l C m n p + L ≤ p * R^4/4)
    (hd' : totalGrowth l C m n p + L ≤ c*n) :
    (∏ i, envelope l Δ C c n p (y i)) ≤ ENNReal.ofReal ((2*C)^m) * ex (-L) := by
  apply product_ceiling hC
  obtain ⟨i,hi⟩ := peak_attained y
  have hv : √p*R ≤ y i := by
    rw [← hi,mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < √(p:ℝ))).mp hz |>.le
  let u := totalGrowth l C m n p + L
  have hb (j : Fin m) : ceiling l Δ C c n p (y j) ≤
      growth l C n * p - (if j = i then u else 0) := by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact fourth_drop hp hC hc hr (hy i) hv hd hd'
    · rw [ite_eq_right hj,sub_zero]
      have hs := pow_le_pow_left₀ (hy j).1 (hy j).2 2
      rw [Real.sq_sqrt (by positivity)] at hs
      exact ceiling_le hC hc hs
  refine le_trans (sum_le_sum (fun j _ => hb j)) ?_
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,u,totalGrowth]
  exact le_of_eq (by ring)


end GraphClustering.Replicate
end
