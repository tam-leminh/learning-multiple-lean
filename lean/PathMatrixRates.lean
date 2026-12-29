module

public import PathMatrixLikelihood
public import DegreeLaw
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Uniform rate bounds on the enlarged parameter set in Step 6 of Lemma 18. -/

@[expose] public section
open Finset Real
namespace GraphClustering.Path
open Degree
noncomputable section

variable {ℓ n : ℕ} [NeZero ℓ] {η θ : Param ℓ} {δ R τ K : ℝ}

def base (η : Param ℓ) (u : Fin ℓ × Fin ℓ) : ℝ :=
  η.2 u.1 * η.2 u.2 / mean η

/-- Joint control of the branching parameter and all unscaled edge rates. -/
theorem rate_lipschitz (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η θ : Param ℓ, InBox δ R η → InBox δ R θ →
      |cg η - cg θ| ≤ K * dist η θ ∧
      ∀ u, |base η u - base θ u| ≤ K * dist η θ := by
  let lo : Param ℓ := (fun _ => δ, fun _ => δ)
  let hi : Param ℓ := (1, fun _ => R)
  let f (η : Param ℓ) := (cg η, base η)
  have hmem (η : Param ℓ) (hη : InBox δ R η) : η ∈ Set.Icc lo hi :=
    ⟨⟨hη.weight, hη.rate⟩, hη.weight_le, hη.rate_le⟩
  have hloc : LocallyLipschitzOn (Set.Icc lo hi) f := by
    intro z hz
    have hw (i : Fin ℓ) : 0 < z.1 i := hδ.trans_le (hz.1.1 i)
    have hr (i : Fin ℓ) : 0 < z.2 i := hδ.trans_le (hz.1.2 i)
    have hD : 0 < mean z := sum_pos (fun i _ => mul_pos (hw i) (hr i)) univ_nonempty
    have hm : ContDiffAt ℝ 1 (mean (ℓ := ℓ)) z := by
      unfold mean
      fun_prop
    have hc : ContDiffAt ℝ 1 (cg (ℓ := ℓ)) z := ContDiffAt.div (by fun_prop) hm hD.ne'
    have hb : ContDiffAt ℝ 1 (base (ℓ := ℓ)) z := by
      apply contDiffAt_pi.mpr
      intro u
      unfold base
      exact ContDiffAt.div (by fun_prop) hm hD.ne'
    have hdiff : ContDiffAt ℝ 1 f z := hc.prodMk hb
    obtain ⟨K, s, hs, hK⟩ := hdiff.exists_lipschitzOnWith
    exact ⟨K, s, nhdsWithin_le_nhds hs, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨K, K.coe_nonneg, fun η θ hη hθ => ?_⟩
  have h := hK.dist_le_mul η (hmem _ hη) θ (hmem _ hθ)
  change dist (cg η, base η) (cg θ, base θ) ≤ _ at h
  rw [Prod.dist_eq, max_le_iff] at h
  refine ⟨by rw [← Real.dist_eq]; exact h.1, fun u => ?_⟩
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ _).trans h.2

/-- Every true upper triangle entry is bounded below by a constant over n. -/
theorem edge_lower (hδ : 0 < δ) (hθ : InBox δ R θ) (ht : |τ| < 1)
    (x : Fin n → Label ℓ) (e : Edge n) (he : e.1 < e.2) :
    (δ ^ 2 * (1 - |τ|) / R) / n ≤ edgeRate θ τ x e := by
  have hm : mean θ ≤ R := by
    calc
      _ ≤ ∑ i, θ.1 i * R :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hθ.rate_le i) (hδ.le.trans (hθ.weight i))
      _ = _ := by rw [← sum_mul, hθ.total, one_mul]
  have hm₀ := Degree.mean_pos hδ hθ
  have hτ := sub_pos.mpr ht
  have hfac : 1 - |τ| ≤ (if (x e.1).2 = (x e.2).2 then 1 + τ else 1 - τ) := by
    split <;> linarith only [le_abs_self τ, neg_le_abs τ]
  rw [edgeRate, ite_eq_left he, ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (div_le_div_of_nonneg_left (by positivity) hm₀ hm).trans
  apply div_le_div_of_nonneg_right _ hm₀.le
  apply mul_le_mul _ hfac hτ.le (by
    exact mul_nonneg (hδ.le.trans (hθ.rate _)) (hδ.le.trans (hθ.rate _)))
  rw [sq]
  exact mul_le_mul (hθ.rate _) (hθ.rate _) hδ.le (hδ.le.trans (hθ.rate _))

omit [NeZero ℓ] in
theorem edge_diff (ht : |τ| ≤ 1) (hK : ∀ u, |base η u - base θ u| ≤ K * dist η θ)
    (x : Fin n → Label ℓ) (e : Edge n) (he : e.1 < e.2) :
    |edgeRate η τ x e - edgeRate θ τ x e| ≤ 2 * K * dist η θ / n := by
  let u := ((x e.1).1, (x e.2).1)
  let t := if (x e.1).2 = (x e.2).2 then 1 + τ else 1 - τ
  have h (η : Param ℓ) : edgeRate η τ x e = t * base η u / n := by
    rw [edgeRate, ite_eq_left he, ← div_div]
    unfold base u t
    ring
  have hfac : |t| ≤ 2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    unfold t
    split <;> rw [abs_le] <;> constructor <;> linarith
  rw [h, h, ← sub_div, ← mul_sub, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), abs_mul,
    mul_assoc 2]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul hfac (hK u) (abs_nonneg _) (by norm_num)

private theorem chi_estimate {p q n d c K : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hl : c / n ≤ q) (hu : q ≤ 1 / 2)
    (hd : |p - q| ≤ 2 * K * d / n) :
    (p - q) ^ 2 / (q * (1 - q)) ≤ (8 * K ^ 2 / c) * d ^ 2 / n := by
  have hq := (div_pos hc hn).trans_le hl
  have hden := mul_le_mul hl (show (1:ℝ) / 2 ≤ 1 - q by linarith) (by norm_num) hq.le
  have hnum := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hnum
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden).trans
  apply (div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ (c/n) * (1/2))).trans_eq
  field_simp
  ring

private theorem edge_bounds (hδ : 0 < δ) (hR : 0 < R) (hθ : InBox δ R θ)
    (ht : |τ| < 1) (hn : 0 < n) (hn' : 4 * R ^ 2 / δ ≤ n)
    (hK : ∀ u, |base η u - base θ u| ≤ K * dist η θ) :
    Interior n θ τ ∧ EdgeChiBound n η θ τ (8 * K ^ 2 / (δ ^ 2 * (1 - |τ|) / R)) := by
  have ht₀ := sub_pos.mpr ht
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hu (x : Fin n → Label ℓ) (e : Edge n) : edgeRate θ τ x e ≤ 1 / 2 := by
    have h := (Degree.rate_bounds hδ hθ ht.le x e).2
    apply h.trans
    rw [div_le_iff₀ hn₀]
    linarith only [hn', show 2 * (2 * R ^ 2 / δ) = 4 * R ^ 2 / δ by ring]
  constructor
  · intro x e he
    refine ⟨lt_of_lt_of_le ?_ (edge_lower hδ hθ ht x e he), lt_of_le_of_lt (hu x e) ?_⟩
    · positivity
    · norm_num
  · intro x e he
    exact chi_estimate hn₀ (by positivity) (edge_lower hδ hθ ht x e he) (hu x e)
      (edge_diff ht.le hK x e he)

/-- Equation (47) with an exponent uniform in the true parameter and
in the fitted grid point. A common conditional law of the loadings and
auxiliary draws may be integrated into F. -/
theorem grid_density_uniform (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (hR : 0 < R)
    (t : ℝ) (ht : t < 1) (A : ℝ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ τ : ℝ, |τ| ≤ t → ∀ (n : ℕ) (η θ : Param ℓ), 0 < n → 4 * R ^ 2 / δ ≤ n →
    InBox δ R η → InBox δ R θ → dist η θ ≤ A * √(log n / n) →
      (∀ F : (Fin n → Label ℓ) → Graph n → ℝ,
        law η τ F = law θ τ (fun x g => density η θ τ x g * F x g)) ∧
      law (n := n) θ τ (fun x g => density η θ τ x g ^ 2) ≤ (n : ℝ) ^ k := by
  obtain ⟨K, _, hK⟩ := rate_lipschitz ℓ hδ R
  let C := 8 * K ^ 2 / (δ ^ 2 * (1 - t) / R)
  have ht₀ := sub_pos.mpr ht
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨(C + ℓ / δ) * A ^ 2, by positivity, fun τ hτ n η θ hn hn' hη hθ hd => ?_⟩
  obtain ⟨hi, he⟩ := edge_bounds hδ hR hθ (hτ.trans_lt ht) hn hn' (hK η θ hη hθ).2
  have hsmall : (8 * K ^ 2 / (δ ^ 2 * (1 - |τ|) / R)) ≤ C := by
    unfold C
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hτ]) (sq_nonneg _)) hR.le
  have hchi : EdgeChiBound n η θ τ C := fun x e h => (he x e h).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))
      (Nat.cast_nonneg n))
  exact ⟨change_density hδ hθ hi η, density_power hn hδ hη hθ hi hC hchi hd⟩

/-- Equation (47) with an exponent uniform in the true parameter and
in the fitted grid point. A common conditional law of the loadings and
auxiliary draws may be integrated into F. -/
theorem grid_density (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (hR : 0 < R)
    (ht : |τ| < 1) (A : ℝ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (n : ℕ) (η θ : Param ℓ), 0 < n → 4 * R ^ 2 / δ ≤ n →
    InBox δ R η → InBox δ R θ → dist η θ ≤ A * √(log n / n) →
      (∀ F : (Fin n → Label ℓ) → Graph n → ℝ,
        law η τ F = law θ τ (fun x g => density η θ τ x g * F x g)) ∧
      law (n := n) θ τ (fun x g => density η θ τ x g ^ 2) ≤ (n : ℝ) ^ k := by
  obtain ⟨k,hk,h⟩ := grid_density_uniform ℓ hδ hR |τ| ht A
  exact ⟨k,hk,h τ le_rfl⟩

/-- Passing from the minimum in the statement to the maximum needed
for truncation under either comparison law. -/
theorem cutoff_transfer {a b t B₁ B₂ : ℝ} (ht : |t| ≤ 1)
    (h : min a b * t ^ 2 ≤ B₁) (hle : B₁ + |a - b| ≤ B₂) :
    max a b * t ^ 2 ≤ B₂ := by
  have ht₂ := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs, one_pow] at ht₂
  have he : max a b = min a b + |a - b| := by
    rcases le_total a b with ha | ha
    · rw [max_eq_right ha, min_eq_left ha, abs_of_nonpos (sub_nonpos.mpr ha)]
      ring
    · rw [max_eq_left ha, min_eq_right ha, abs_of_nonneg (sub_nonneg.mpr ha)]
      ring
  rw [he, add_mul]
  exact (add_le_add h (mul_le_of_le_one_right (abs_nonneg _) ht₂)).trans hle

end
end GraphClustering.Path

