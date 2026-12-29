module

public import LoadMixtureControl
public import PairDirection

/-! A uniform bound for n times the exceptional probability. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Probe

variable {ℓ n p : ℕ} {P : Population ℓ} {δ b : ℝ}

def prior (P : Population ℓ) (x : Types ℓ n) := ∏ i, P.π (x i)

theorem prior_pos (P : Population ℓ) (x : Types ℓ n) : 0 ≤ prior P x :=
  prod_nonneg fun _ _ => (P.positive _).le

theorem prior_sum (P : Population ℓ) (n : ℕ) : ∑ x : Types ℓ n, prior P x = 1 :=
  product_total (w := fun _ : Fin n => P.π) fun _ => P.total

def variance (P : Population ℓ) (v : Fin ℓ → ℝ) := ∑ j, P.π j * (v j)^2

def avgCost (P : Population ℓ) (b δ : ℝ) :=
  (variance P (fun i => P.a i - 1) +
    variance P (fun i => P.a i ^ 2 - avgSq P) + 2*b) / δ^2

theorem avgCost_nonneg (P : Population ℓ) (hb : 1 ≤ b) (δ : ℝ) : 0 ≤ avgCost P b δ := by
  have hv (v : Fin ℓ → ℝ) : 0 ≤ variance P v :=
    sum_nonneg fun _ _ => mul_nonneg (P.positive _).le (sq_nonneg _)
  exact div_nonneg (add_nonneg (add_nonneg (hv _) (hv _)) (by linarith)) (sq_nonneg _)

private theorem centered_pair (v : Fin ℓ → ℝ) (hv : ∑ j, P.π j * v j = 0)
    (i j : Fin n) :
    ∑ x : Types ℓ n, prior P x * (v (x i) * v (x j)) =
      if i = j then variance P v else 0 := by
  let f (k : Fin n) (a : Fin ℓ) := P.π a * ((if k = i then v a else 1) *
    (if k = j then v a else 1))
  have he (x : Types ℓ n) : prior P x * (v (x i)*v (x j)) = ∏ k, f k (x k) := by
    simp only [f,prod_mul_distrib,prior]
    simp
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ => Fin ℓ) f,
    ← mul_prod_erase _ _ (mem_univ i)]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hu : (∏ k ∈ univ.erase i, ∑ a, f k a) = 1 :=
      prod_eq_one fun k hk => by simp [f,(mem_erase.mp hk).1,P.total]
    rw [hu,mul_one]
    simp [f,variance,sq]
  simp [f,h,hv]

theorem centered_avg (v : Fin ℓ → ℝ) (hv : ∑ j, P.π j * v j = 0) (n : ℕ) :
    ∑ x : Types ℓ n, prior P x * (∑ i, v (x i))^2 = n * variance P v := by
  simp only [sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then variance P v else 0) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => centered_pair v hv i j
    _ = _ := by simp

private theorem direction_tail (hp : 0 < p) (hd : 0 < δ) :
    (stdGaussian (E p)).real {w | (1+δ)*p < ‖w‖^2} ≤ 2 / (p * δ^2) := by
  have hm : MeasurePreserving (WithLp.toLp 2) (Cycle.noise (Fin p)) (stdGaussian (E p)) :=
    ⟨WithLp.measurable_toLp _ _,map_pi_eq_stdGaussian⟩
  have hs : MeasurableSet {w : E p | (1+δ)*p < ‖w‖^2} := by measurability
  have : IsProbabilityMeasure (Cycle.noise (Fin p)) := by unfold Cycle.noise; infer_instance
  rw [← hm.measureReal_preimage hs.nullMeasurableSet]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (PairTest.direction_concentration hp hd)
  intro w hw
  change (1+δ)*p < ‖WithLp.toLp 2 w‖^2 at hw
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] at hw
  change δ < |(∑ j, w j ^ 2) / (p:ℝ) - 1|
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
  rw [add_comm]
  exact hw

def excessMass (P : Population ℓ) (δ : ℝ) (x : Types ℓ n) (p : ℕ) :=
  n * (trim (retain P δ x p)ᶜ).real Set.univ

private theorem excessMass_point (P : Population ℓ) (hd : 0 < δ) (hb : 1 ≤ b)
    (h : Side n p b) (x : Types ℓ n) :
    excessMass P δ x p ≤
      (((∑ i, (P.a (x i)-1))^2 + (∑ i, (P.a (x i)^2 - avgSq P))^2)/n + 2*b) / δ^2 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast h.hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  rw [excessMass,measureReal_def,trim,Measure.restrict_apply_univ,← measureReal_def]
  by_cases hx : Typical P δ x
  · have hsub : (retain P δ x p)ᶜ ⊆ {w | (1+δ)*p < ‖w‖^2} := by
      intro w hw
      exact lt_of_not_ge fun hw' => hw ⟨hx,hw'⟩
    refine (mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans
      (direction_tail h.hp hd)) hn.le).trans ?_
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    field_simp
    linarith [h.aspect]
  have hh : (δ*n)^2 ≤ (∑ i, (P.a (x i)-1))^2 + (∑ i, (P.a (x i)^2 - avgSq P))^2 := by
    unfold Typical at hx
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    by_cases h₁ : (∑ i, P.a (x i)) ≤ (1+δ)*n
    · have h₂ := lt_of_not_ge fun h₂ => hx ⟨h₁,h₂⟩
      exact (pow_le_pow_left₀ (by positivity) (by linarith only [h₂]) 2).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    exact (pow_le_pow_left₀ (by positivity) (by linarith only [h₁]) 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have hm : (stdGaussian (E p)).real (retain P δ x p)ᶜ ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine (mul_le_of_le_one_right hn.le hm).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_add_of_nonneg_right (by linarith : 0 ≤ 2*b))
  rw [le_div_iff₀ hn]
  exact le_trans (by ring_nf; exact le_rfl) hh

theorem excessMass_avg (P : Population ℓ) (hd : 0 < δ) (hb : 1 ≤ b) (h : Side n p b) :
    ∑ x : Types ℓ n, prior P x * excessMass P δ x p ≤ avgCost P b δ := by
  have h₁ : ∑ j, P.π j * (P.a j - 1) = 0 := by
    simp_rw [mul_sub,mul_one,sum_sub_distrib,P.mean_a,P.total,sub_self]
  have h₂ : ∑ j, P.π j * (P.a j ^ 2 - avgSq P) = 0 := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,P.total,one_mul,avgSq,sub_self]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (excessMass_point P hd hb h x) (prior_pos P x)).trans_eq ?_
  simp only [← mul_div_assoc,mul_add,sum_add_distrib,← sum_div,← sum_mul]
  rw [prior_sum,one_mul,centered_avg _ h₁,centered_avg _ h₂,avgCost]
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  field_simp

end GraphClustering.LoadingPath
end

