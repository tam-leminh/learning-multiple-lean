module

public import NetEvalExp

/-! Uniform posterior accuracy without a lower bound on the degree
probabilities. Relative errors cancel in each normalized coordinate.
This argument also gives uniform errors for all bounded nonnegative
conditional moments. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval

open Degree

variable {ℓ n J k : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ}

/-- Both inequalities remain valid for a large error parameter. -/
structure Close (ε a b : ℝ) : Prop where
  lower : (1 - ε) * b ≤ a
  upper : (1 - ε) * a ≤ b

theorem Within.ratio {ε a b m s : ℝ} (h : Within ε a b) (hd : Within ε m s)
    (ha : 0 ≤ a) (hm : 0 < m) : Close ε (a/m) (b/s) := by
  have hs := hm.trans_le hd.upper
  constructor
  · rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right h.lower hs.le).trans
      (div_le_div_of_nonneg_left ha hm hd.upper)
  · rw [← mul_div_assoc, div_le_div_iff₀ hm hs, mul_right_comm, mul_comm _ a]
    exact mul_le_mul_of_nonneg_left hd.lower ha |>.trans
      (mul_le_mul_of_nonneg_right h.upper hm.le)

theorem Close.abs_sub {ε a b M : ℝ} (h : Close ε a b)
    (hε : 0 ≤ ε) (ha : a ≤ M) (hb : b ≤ M) :
    |a-b| ≤ ε*M := by
  rw [abs_le]
  constructor
  · linarith only [h.lower, mul_le_mul_of_nonneg_left hb hε]
  · linarith only [h.upper, mul_le_mul_of_nonneg_left ha hε]

variable [NeZero ℓ]

theorem approxPosterior_bounds (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : R < (n:ℝ)) (hJ : 0 < J) (k : ℕ) (i : Fin ℓ) :
    0 < approxPosterior n J η k i ∧
      Close (err n J R) (approxPosterior n J η k i) (posterior η k i) := by
  obtain ⟨hp,he⟩ := approxMass_bounds hδ hη hn hJ k
  obtain ⟨h₁,h₂⟩ := approxPhi_bounds hn hJ (hδ.trans_le (hη.rate i)) (hη.rate_le i) k
  have hw := hδ.trans_le (hη.weight i)
  exact ⟨div_pos (mul_pos hw h₁) hp, (h₂.scale hw.le).ratio he (mul_pos hw h₁).le hp⟩

theorem approxPosterior_sum (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : R < (n:ℝ)) (hJ : 0 < J) (k : ℕ) :
    ∑ i, approxPosterior n J η k i = 1 := by
  unfold approxPosterior
  rw [← sum_div]
  exact div_self (approxMass_bounds hδ hη hn hJ k).1.ne'

/-- Simultaneously for all degrees, even where the mass is very small. -/
theorem approxPosterior_error (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : R < (n:ℝ)) (hJ : 0 < J) (k : ℕ) (i : Fin ℓ) :
    |approxPosterior n J η k i - posterior η k i| ≤ R^2 / (n:ℝ)^J := by
  have h (j : Fin ℓ) := approxPosterior_bounds hδ hη hn hJ k j
  have hu : approxPosterior n J η k i ≤ 1 :=
    (single_le_sum (f := approxPosterior n J η k) (fun j _ => (h j).1.le)
      (mem_univ i)).trans_eq (approxPosterior_sum hδ hη hn hJ k)
  have hv : posterior η k i ≤ 1 :=
    (single_le_sum (f := posterior η k) (fun j _ => (posterior_pos hδ hη k j).le)
      (mem_univ i)).trans_eq (posterior_sum hδ hη k)
  exact ((h i).2.abs_sub (err_nonneg n J R) hu hv).trans_eq (mul_one _)

/-- The same estimate with unit constant and any prescribed power,
using one additional unit of arithmetic precision. -/
theorem approxPosterior_eventually (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ), InBox δ R η →
      ∀ (J k : ℕ) (i : Fin ℓ),
        |approxPosterior n (J+1) η k i - posterior η k i| ≤ 1 / (n:ℝ)^J := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop R),
    ht.eventually (eventually_ge_atTop (R^2))] with n hn hn' hn''
  intro η hη J k i
  refine (approxPosterior_error hδ hη hn' (Nat.succ_pos J) k i).trans ?_
  refine (div_le_div_of_nonneg_right hn'' (by positivity : 0 ≤ (n:ℝ)^(J+1))).trans_eq ?_
  rw [pow_succ]
  field_simp

variable {v : Fin ℓ → ℝ} {U : ℝ}

theorem approxAvg_bounds (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : R < (n:ℝ)) (hJ : 0 < J) (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, v i ≤ U)
    (k : ℕ) :
    0 ≤ approxAvg n J η v k ∧ approxAvg n J η v k ≤ U ∧
      Close (err n J R) (approxAvg n J η v k) (avg η v k) := by
  have h (j : Fin ℓ) := approxPosterior_bounds hδ hη hn hJ k j
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (h i).1.le (hv i)), ?_, ?_⟩
  · calc
      _ ≤ ∑ i, approxPosterior n J η k i * U :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (h i).1.le
      _ = U := by rw [← sum_mul,approxPosterior_sum hδ hη hn hJ k,one_mul]
  constructor
  · unfold avg approxAvg
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h i).2.lower (hv i)
  · unfold avg approxAvg
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h i).2.upper (hv i)

theorem approxAvg_error (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : R < (n:ℝ)) (hJ : 0 < J) (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, v i ≤ U)
    (k : ℕ) : |approxAvg n J η v k - avg η v k| ≤ err n J R * U := by
  obtain ⟨_,h₁,h₂⟩ := approxAvg_bounds hδ hη hn hJ hv hu k
  exact h₂.abs_sub (err_nonneg _ _ _) h₁ (avg_le hδ hη hu k)

end GraphClustering.NetEval
end
