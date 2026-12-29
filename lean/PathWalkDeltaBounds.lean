module

public import PathWalkDelta

/-! Measurability and uniform bounds for the endpoint weights.
These estimates involve no bound on the degrees or the candidate index set. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset MeasureTheory
open scoped Classical

variable {j n L D ℓ : ℕ}

theorem signSqrt_measurable (x : Fin n → Label ℓ) (g : Graph n) (v : Fin n) :
    Measurable (fun u => signSqrt x g u v) := by
  have hr : Measurable (fun a : AuxRow n ℓ => a.2 (a.1 (Basis.degIdx g v))) :=
    measurable_from_prod_countable_right fun _ => measurable_pi_apply _
  exact measurable_const.mul ((hr.comp (measurable_pi_apply v)).sqrt)

variable (opened : Bool) (r : Basis.Word (j+1) D L) (e : Fin (j+1) → Candidate)
    (p : Fin (j+1) → Seg n L) (i : Fin n) (a : Mask (j+1))
    (x : Fin n → Label ℓ) (g : Graph n)

theorem connector_measurable :
    Measurable (fun u => connector opened p (signSqrt x g u)) := by
  by_cases h : Linked p
  · cases opened
    · simp only [connector, ite_eq_left h, Bool.false_eq_true, ite_false]
      exact measurable_const
    · simp only [connector, ite_eq_left h, ite_true]
      exact (signSqrt_measurable x g _).mul (signSqrt_measurable x g _)
  · simp only [connector, ite_eq_right h]
    exact measurable_const

theorem W_measurable : Measurable (W opened r p x g) :=
  (connector_measurable opened p x g).mul measurable_const

theorem Wdeleted_measurable : Measurable (fun u => Wdeleted opened r p x g u i) :=
  (connector_measurable opened p x (deleteVertex g i)).mul measurable_const

theorem Wraw_measurable : Measurable (Wraw opened e p x g) :=
  (connector_measurable opened p x g).mul measurable_const

theorem delta_measurable : Measurable (delta opened r p i a x g) := by
  by_cases h : Good p (some i) a ∧ a = selected p i g
  · have he : delta opened r p i a x g =
        fun u => W opened r p x g u - Wdeleted opened r p x g u i := by
      funext u
      rw [delta, ite_eq_left h]
    rw [he]
    exact (W_measurable opened r p x g).sub (Wdeleted_measurable opened r p i x g)
  · have he : delta opened r p i a x g = fun _ => 0 := by
      funext u
      rw [delta, ite_eq_right h]
    rw [he]
    exact measurable_const

variable (u : Aux n ℓ) (hu : ∀ v l, (u v).2 l ∈ Set.Icc (0:ℝ) 2)
    {t₀ G : ℝ}

include hu in
theorem signSqrt_abs_le (v : Fin n) : |signSqrt x g u v| ≤ Real.sqrt 2 := by
  rw [signSqrt, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : |(if (x v).2 then (1:ℝ) else -1)| = 1 := by split <;> simp
  rw [h, one_mul]
  exact Real.sqrt_le_sqrt (hu v _).2

include hu in
theorem connector_abs_le : |connector opened p (signSqrt x g u)| ≤ 2 := by
  unfold connector
  split_ifs
  · rw [abs_mul]
    exact (mul_le_mul (signSqrt_abs_le x g u hu _) (signSqrt_abs_le x g u hu _)
      (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by norm_num))
  all_goals norm_num

theorem flag_abs_le (d : Fin n → ℕ) (s : Basis.Index D L) (t : Seg n L) :
    |flag d s t| ≤ 1 := by
  unfold flag
  split <;> simp

include hu in
theorem W_abs_le : |W opened r p x g u| ≤ 2 := by
  rw [W, abs_mul, abs_prod]
  have hb := prod_le_prod₀ (s := univ) (fun _ _ => abs_nonneg _)
    (fun k _ => flag_abs_le (Degree.degree g) (r k) (p k))
  simpa using mul_le_mul (connector_abs_le opened p x g u hu) hb
    (prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)

include hu in
theorem Wdeleted_abs_le : |Wdeleted opened r p x g u i| ≤ 2 := by
  rw [Wdeleted, abs_mul, abs_prod]
  have hb (k : Fin (j+1)) :
      |if hit (p k) i then 0 else flag (Degree.degree (deleteVertex g i)) (r k) (p k)| ≤ 1 := by
    split
    · simp
    · exact flag_abs_le _ _ _
  simpa using mul_le_mul (connector_abs_le opened p x (deleteVertex g i) u hu)
    (prod_le_prod₀ (s := univ) (fun _ _ => abs_nonneg _) (fun k _ => hb k))
    (prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)

include hu in
theorem delta_abs_le : |delta opened r p i a x g u| ≤ 4 := by
  unfold delta
  split
  · exact (abs_sub _ _).trans ((add_le_add (W_abs_le opened r p x g u hu)
      (Wdeleted_abs_le opened r p i x g u hu)).trans_eq (by norm_num))
  · norm_num

theorem coeff_abs_le (d : Fin n → ℕ) (c : Candidate) (s : Seg n L)
    (hc : Basis.Bounded t₀ G c) : |coeff d c s| ≤ max 1 (max G (G^2)) := by
  refine le_trans ?_ (le_max_right _ _)
  unfold coeff
  split
  · exact (hc.g _).trans (le_max_left _ _)
  rw [abs_mul]
  refine le_trans ?_ (le_max_right _ _)
  rw [sq]
  exact mul_le_mul (hc.h _) (hc.h _) (abs_nonneg _) ((abs_nonneg _).trans (hc.h 0))

include hu in
theorem Wraw_abs_le (he : ∀ k, Basis.Bounded t₀ G (e k)) :
    |Wraw opened e p x g u| ≤ 2 * (max 1 (max G (G^2)))^(j+1) := by
  rw [Wraw, abs_mul, abs_prod]
  have hb := prod_le_prod₀ (s := univ) (fun _ _ => abs_nonneg _)
    (fun k _ => coeff_abs_le (Degree.degree g) (e k) (p k) (he k))
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    mul_le_mul (connector_abs_le opened p x g u hu) hb
      (prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)

end GraphClustering.Path.Walk
end
