module

public import PathMatrixEdge
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Appendix N, (47). Exact change of graph and label law. Additional
variables with the same conditional law can be averaged into the test
function before applying the identities below. -/

@[expose] public section
open Finset Real
namespace GraphClustering.Path
open Degree
noncomputable section

variable {ℓ n : ℕ} {η θ : Param ℓ} {δ R τ C : ℝ}

def law (η : Param ℓ) (τ : ℝ) (F : (Fin n → Label ℓ) → Graph n → ℝ) : ℝ :=
  ∑ x : Fin n → Label ℓ, (∏ v, labelWeight η (x v)) * edgeAvg (edgeRate η τ x) (F x)

def labelRatio (η θ : Param ℓ) (x : Fin n → Label ℓ) : ℝ :=
  ∏ v, labelWeight η (x v) / labelWeight θ (x v)

def edgeRatio (p q : Edge n → ℝ) (g : Graph n) : ℝ :=
  ∏ e, coin (p e) (g e) / coin (q e) (g e)

def density (η θ : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) : ℝ :=
  labelRatio η θ x * edgeRatio (edgeRate η τ x) (edgeRate θ τ x) g

/-- The edge probabilities on the strictly upper triangle are in the
open unit interval. Other coins are always false under both models. -/
def Interior (n : ℕ) (θ : Param ℓ) (τ : ℝ) : Prop :=
  ∀ (x : Fin n → Label ℓ) (e : Edge n), e.1 < e.2 →
    edgeRate θ τ x e ∈ Set.Ioo (0 : ℝ) 1

theorem change_density (hδ : 0 < δ) (hθ : InBox δ R θ) (hi : Interior n θ τ)
    (η : Param ℓ) (F : (Fin n → Label ℓ) → Graph n → ℝ) :
    law η τ F = law θ τ (fun x g => density η θ τ x g * F x g) := by
  unfold law edgeAvg
  refine sum_congr rfl fun x _ => ?_
  have hlabel : (∏ v, labelWeight θ (x v)) * labelRatio η θ x =
      ∏ v, labelWeight η (x v) := by
    rw [labelRatio, ← prod_mul_distrib]
    apply prod_congr rfl
    intro v _
    have hp : 0 < labelWeight θ (x v) := half_pos (hδ.trans_le (hθ.weight _))
    exact mul_div_cancel₀ _ hp.ne'
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have hedge : (∏ e, coin (edgeRate θ τ x e) (g e)) *
      edgeRatio (edgeRate η τ x) (edgeRate θ τ x) g =
      ∏ e, coin (edgeRate η τ x e) (g e) := by
    rw [edgeRatio, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    by_cases h : e.1 < e.2
    · obtain ⟨hp, hq⟩ := hi x e h
      have hc : 0 < coin (edgeRate θ τ x e) (g e) := by
        unfold coin
        split
        · exact hp
        · exact sub_pos.mpr hq
      exact mul_div_cancel₀ _ hc.ne'
    · cases he : g e <;> simp [coin, edgeRate, h]
  rw [← hlabel, ← hedge]
  simp only [density]
  ring

def chi (η θ : Param ℓ) : ℝ := ∑ i, (η.1 i - θ.1 i) ^ 2 / θ.1 i

theorem label_second (hδ : 0 < δ) (hη : InBox δ R η) (hθ : InBox δ R θ) :
    (∑ x : Fin n → Label ℓ, (∏ v, labelWeight θ (x v)) * labelRatio η θ x ^ 2) =
      (1 + chi η θ) ^ n := by
  let f (u : Label ℓ) := labelWeight θ u * (labelWeight η u / labelWeight θ u) ^ 2
  have h : (∑ u, f u) = 1 + chi η θ := by
    calc
      _ = ∑ i, (2 * η.1 i - θ.1 i + (η.1 i - θ.1 i) ^ 2 / θ.1 i) := by
        unfold Label
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        have hi := hδ.trans_le (hθ.weight i)
        simp only [Fintype.sum_bool, f, labelWeight]
        field_simp
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hη.total, hθ.total, chi]
        ring
  calc
    _ = ∑ x : Fin n → Label ℓ, ∏ v, f (x v) := by
      refine sum_congr rfl fun x _ => ?_
      rw [labelRatio, ← prod_pow, ← prod_mul_distrib]
    _ = ∏ _ : Fin n, ∑ u, f u :=
      (Fintype.prod_sum (κ := fun _ => Label ℓ) (fun _ : Fin n => f)).symm
    _ = _ := by simp [h]

theorem edge_second (p q : Edge n → ℝ) :
    edgeAvg q (fun g => edgeRatio p q g ^ 2) =
      ∏ e, ∑ b : Bool, coin (q e) b * (coin (p e) b / coin (q e) b) ^ 2 := by
  rw [Fintype.prod_sum (κ := fun _ => Bool)
    (fun e b => coin (q e) b * (coin (p e) b / coin (q e) b) ^ 2)]
  unfold edgeAvg
  refine sum_congr rfl fun g _ => ?_
  simp only [edgeRatio, ← prod_pow, ← prod_mul_distrib]

def EdgeChiBound (n : ℕ) (η θ : Param ℓ) (τ C : ℝ) : Prop :=
  ∀ (x : Fin n → Label ℓ) (e : Edge n), e.1 < e.2 →
    let p := edgeRate η τ x e
    let q := edgeRate θ τ x e
    (p - q) ^ 2 / (q * (1 - q)) ≤ C * dist η θ ^ 2 / n

theorem edge_second_bound (hn : 0 < n) (hi : Interior n θ τ)
    (hC : 0 ≤ C) (hd : EdgeChiBound n η θ τ C) (x : Fin n → Label ℓ) :
    edgeAvg (edgeRate θ τ x)
      (fun g => edgeRatio (edgeRate η τ x) (edgeRate θ τ x) g ^ 2) ≤
      exp (C * n * dist η θ ^ 2) := by
  let d := C * dist η θ ^ 2 / n
  have hd₀ : 0 ≤ d := by unfold d; positivity
  rw [edge_second]
  calc
    _ ≤ ∏ _ : Edge n, exp d := by
      apply prod_le_prod₀
      · intro e _
        by_cases h : e.1 < e.2
        · obtain ⟨hp, hq⟩ := hi x e h
          rw [edge_second_ratio _ hp hq]
          have := sub_pos.mpr hq
          positivity
        · simp [coin, edgeRate, h]
      · intro e _
        apply le_trans _ (add_one_le_exp d)
        by_cases h : e.1 < e.2
        · obtain ⟨hp, hq⟩ := hi x e h
          rw [edge_second_ratio _ hp hq, add_comm]
          exact add_le_add_left (hd x e h) _
        · simpa [coin, edgeRate, h] using hd₀
    _ = exp (C * n * dist η θ ^ 2) := by
      simp only [prod_const, card_univ, Edge, Fintype.card_prod, Fintype.card_fin, ← exp_natCast_mul]
      congr 1
      unfold d
      push_cast
      field_simp

/-- First inequality of (47) on the finite label and graph law. -/
theorem density_second (hn : 0 < n) (hδ : 0 < δ) (hη : InBox δ R η)
    (hθ : InBox δ R θ) (hi : Interior n θ τ) (hC : 0 ≤ C) (hd : EdgeChiBound n η θ τ C) :
    law (n := n) θ τ (fun x g => density η θ τ x g ^ 2) ≤
      exp (C * n * dist η θ ^ 2) * (1 + chi η θ) ^ n := by
  rw [← label_second hδ hη hθ, mul_sum]
  unfold law
  refine sum_le_sum fun x _ => ?_
  have hw : 0 ≤ ∏ v, labelWeight θ (x v) :=
    prod_nonneg fun _ _ => div_nonneg (hδ.le.trans (hθ.weight _)) (by norm_num)
  have he := mul_le_mul_of_nonneg_left (edge_second_bound hn hi hC hd x)
    (mul_nonneg hw (sq_nonneg (labelRatio η θ x)))
  refine le_trans ?_ (he.trans_eq (mul_comm _ _))
  apply le_of_eq
  rw [mul_assoc]
  congr 1
  unfold edgeAvg
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [density, mul_pow]
  ring

theorem chi_bounds (η : Param ℓ) (hδ : 0 < δ) (hθ : InBox δ R θ) :
    0 ≤ chi η θ ∧ chi η θ ≤ (ℓ / δ) * dist η θ ^ 2 := by
  constructor
  · exact sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hδ.le.trans (hθ.weight i))
  calc
    _ ≤ ∑ _ : Fin ℓ, dist η θ ^ 2 / δ := by
      refine sum_le_sum fun i _ => ?_
      have h : |η.1 i - θ.1 i| ≤ dist η θ := by
        rw [← Real.dist_eq, Prod.dist_eq]
        exact (dist_le_pi_dist _ _ _).trans (le_max_left _ _)
      rw [← sq_abs]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2)
        (hδ.le.trans (hθ.weight i))).trans (div_le_div_of_nonneg_left (sq_nonneg _) hδ (hθ.weight i))
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Polynomial second moment for the fitting radius of Lemma 17.
The exponent can be chosen independently of the particular grid point. -/
theorem density_power (hn : 0 < n) (hδ : 0 < δ) (hη : InBox δ R η)
    (hθ : InBox δ R θ) (hi : Interior n θ τ) (hC : 0 ≤ C) (hd : EdgeChiBound n η θ τ C)
    {A : ℝ} (hfit : dist η θ ≤ A * √(log n / n)) :
    law (n := n) θ τ (fun x g => density η θ τ x g ^ 2) ≤
      (n : ℝ) ^ ((C + ℓ / δ) * A ^ 2) := by
  obtain ⟨hc, hc'⟩ := chi_bounds η hδ hθ
  refine (density_second hn hδ hη hθ hi hC hd).trans ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hr := pow_le_pow_left₀ dist_nonneg hfit 2
  rw [mul_pow, sq_sqrt (div_nonneg hlog hn'.le)] at hr
  have hb : 1 + chi η θ ≤ exp ((ℓ / δ) * dist η θ ^ 2) := by
    rw [add_comm]
    exact (add_le_add_left hc' _).trans (add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n)
    (exp_pos (C * n * dist η θ ^ 2)).le).trans
  rw [← exp_natCast_mul, ← exp_add, Real.rpow_def_of_pos hn', exp_le_exp]
  calc
    _ = ((C + ℓ / δ) * n) * dist η θ ^ 2 := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hr (by positivity :
        0 ≤ (C + ℓ / δ) * n)).trans_eq
      field_simp

end
end GraphClustering.Path

