module

public import NetFit
public import Mathlib.Data.Nat.Log

/-! A degree fit on a dyadic mesh. The frequencies still use all n vertices.
Rounding up only the mesh parameter makes every fitted Poisson rate a
multiple of a dyadic fraction of the fixed inverse scale. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformFit

open Finset Filter Degree Path.Basis

variable {ℓ n : ℕ} {δ R : ℝ}

/-- The smallest power of two at least n, with value one at zero. -/
def mesh (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem le_mesh (n : ℕ) : n ≤ mesh n := Nat.le_pow_clog (by decide) n

theorem mesh_lt_two_mul (hn : 0 < n) : mesh n < 2*n := by
  unfold mesh
  cases he : Nat.clog 2 n with
  | zero => simp only [pow_zero]; omega
  | succ k =>
    have h := Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)
    rw [pow_succ]
    omega

theorem mesh_le_two_mul (hn : 0 < n) : mesh n ≤ 2*n := (mesh_lt_two_mul hn).le

theorem depth_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem scaled_pow (c k : ℕ) (hn : 0 < n) :
    (c * mesh n) ^ k ≤ (c * 2) ^ k * n ^ k := by
  rw [← Nat.mul_pow, Nat.mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (mesh_le_two_mul hn)) _

theorem fit_work_bound (ℓ d : ℕ) (hn : 0 < n) :
    NetFit.fitWork ℓ d (mesh n) ≤
      NetFit.fitWork ℓ d 1 * 2^(2*(2*ℓ-1)+3) * n^(2*(2*ℓ-1)+3) := by
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact (NetFit.fitWork_poly ℓ d _ (mesh_pos n)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mesh_le_two_mul hn) _))

theorem index_card (ℓ d n : ℕ) [NeZero ℓ] :
    Fintype.card (NetFit.Index ℓ d (mesh n)) = (d*d*mesh n)^(2*ℓ-1) := by
  change Fintype.card (NetFit.Code ℓ (d * (d * mesh n))) = _
  rw [NetFit.code_card, Nat.mul_assoc]

theorem index_bound (ℓ d : ℕ) [NeZero ℓ] (hn : 0 < n) :
    Fintype.card (NetFit.Index ℓ d (mesh n)) ≤ (d*d*2)^(2*ℓ-1) * n^(2*ℓ-1) := by
  rw [index_card]
  exact scaled_pow _ _ hn

variable [NeZero ℓ]

noncomputable def fit (δ R : ℝ) (n : ℕ) : (Fin (2*ℓ) → ℝ) → Param ℓ :=
  NetFit.fit δ R (mesh n)

theorem fit_spec (hδ : 0 < δ) (hR : δ ≤ R) (n : ℕ) (z : Fin (2*ℓ) → ℝ)
    {η : Param ℓ} (hη : InBox δ R η) :
    InBox (δ/2) (R+1) (fit δ R n z) ∧
      ∃ i : NetFit.Index ℓ (NetFit.scale δ R) (mesh n),
        fit δ R n z = NetFit.point (NetFit.scale δ R * mesh n) i := by
  obtain ⟨h,hi,_⟩ := NetFit.fit_spec hδ hR (mesh_pos n) z hη
  exact ⟨h,hi⟩

theorem fit_rates (hδ : 0 < δ) (hR : δ ≤ R) (n : ℕ) (z : Fin (2*ℓ) → ℝ)
    {η : Param ℓ} (hη : InBox δ R η) (i : Fin ℓ) :
    let d := NetFit.scale δ R
    ∃ j : Fin (d*(d*mesh n)), (fit δ R n z).2 i = (j.val:ℝ) / ((d*mesh n:ℕ):ℝ) := by
  obtain ⟨c,hc⟩ := (fit_spec hδ hR n z hη).2
  rw [hc]
  exact ⟨c.2 i,rfl⟩

theorem fit_grid (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    FitGrid {ξ : Param ℓ | InBox (δ/2) (R+1) ξ}
      ((NetFit.scale δ R * NetFit.scale δ R * 2) ^ (2*ℓ - 1)) (fit δ R) := by
  intro n hn
  obtain ⟨hm,T,hc,hT,ht⟩ := NetFit.fit_grid hδ hR hbox _ (mesh_pos n)
  rw [← Nat.mul_pow] at hc
  exact ⟨hm,T,hc.trans (scaled_pow _ _ hn),hT,ht⟩

theorem fit_accuracy (hδ : 0 < δ) (hR : δ ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∀ z : Fin (2*ℓ) → ℝ, ∀ η : Param ℓ, InBox δ R η →
      paramDistance (fit δ R n z) η ≤ B * (1 / n + dist z (first η)) := by
  obtain ⟨B,hB,hfit⟩ := NetFit.fit_accuracy (ℓ := ℓ) hδ hR
  refine ⟨B,hB,fun n hn z η hη => ?_⟩
  refine (hfit _ (mesh_pos n) z η hη).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  exact add_le_add_left (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast le_mesh n : (n:ℝ) ≤ mesh n)) _

private theorem mesh_le_rate (hn : 0 < n) (he : Real.exp 1 ≤ n) :
    1 / (n : ℝ) ≤ Real.sqrt (Real.log n / n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by positivity)).mpr he
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hn' (by positivity))).trans
    (div_le_div_of_nonneg_right hlog (by positivity))

theorem fit_tail (hδ : 0 < δ) (hR : δ ≤ R) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ),
      InBox δ R η → |τ| ≤ 1 →
      graphAvg (n := n) η τ (fun g =>
        if C * Real.sqrt (Real.log n / n) < paramDistance (fit δ R n (histogram ℓ g)) η
        then 1 else 0) ≤ C * (n : ℝ) ^ (-M) := by
  obtain ⟨B,hB,hfit⟩ := fit_accuracy (ℓ := ℓ) hδ hR
  obtain ⟨C,hC,hhistC⟩ := histogram_concentration (ℓ := ℓ) hδ hR M hM
  let D := max C (B * (1 + C))
  have hCD : C ≤ D := le_max_left _ _
  refine ⟨D, hC.trans_le hCD, ?_⟩
  filter_upwards [hhistC, eventually_gt_atTop (0 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * R ^ 2 / δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))]
    with n hhistn hn hsize he
  intro η τ hη ht
  refine le_trans ?_ ((hhistn η τ hη ht).trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
  apply graph_mono hδ hη ht hsize
  intro g
  let t := Real.sqrt (Real.log n / n)
  by_cases hbad : C * t < dist (histogram ℓ g) (first η)
  · rw [ite_eq_left hbad]
    split <;> norm_num
  · have hgood : paramDistance (fit δ R n (histogram ℓ g)) η ≤ D * t := by
      calc
        _ ≤ B * (1 / n + dist (histogram ℓ g) (first η)) := hfit n hn _ η hη
        _ ≤ B * (t + C * t) := mul_le_mul_of_nonneg_left
          (add_le_add (mesh_le_rate hn he) (le_of_not_gt hbad)) hB.le
        _ = B * (1 + C) * t := by ring
        _ ≤ D * t := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    rw [ite_eq_right (not_lt.mpr hgood), ite_eq_right hbad]

/-- A single measurable estimator has the stated finite range and the
uniform concentration estimate at every polynomial confidence level. -/
theorem fit_estimation (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    ∃ A : ℕ, 0 < A ∧ FitGrid {ξ : Param ℓ | InBox (δ/2) (R+1) ξ} A (fit δ R) ∧
      ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ),
      InBox δ R η → |τ| ≤ 1 →
      graphAvg (n := n) η τ (fun g =>
        if C * Real.sqrt (Real.log n / n) < paramDistance (fit δ R n (histogram ℓ g)) η
        then 1 else 0) ≤ C * (n : ℝ) ^ (-M) := by
  have := NetFit.scale_pos δ R
  exact ⟨_, by positivity, fit_grid hδ hR hbox, fit_tail hδ hR⟩

end GraphClustering.UniformFit
