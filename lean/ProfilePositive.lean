module

public import Degree
public import Profile
public import ProfileMoments
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The inner product of two profiles at a common degree law, Appendix O. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

variable {ℓ : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e e' : Triple ℓ}

/-- The closed form in (48). -/
def rawProduct (η : Param ℓ) (e e' : Triple ℓ) : ℝ :=
  vertexProduct η e e' + mean η * (e.2.2 * e'.2.2) * endpointProduct η e e' ^ 2 /
    (1 - cg η * (e.2.2 * e'.2.2))

private theorem hasSum_product {α β : Type*} {f : α → ℝ} {g : β → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun p : α × β => f p.1 * g p.2) (x * y) := by
  apply hf.mul hg
  apply summable_abs_iff.mp
  simp only [abs_mul]
  exact hf.summable.abs.mul_of_nonneg hg.summable.abs (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _)

variable [NeZero ℓ]

/-- Equation (48), with a single absolutely convergent sum over all
coordinates. Both endpoint degrees and the path length are summed. -/
theorem rawProduct_hasSum (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    HasSum (fun i => raw η e i * raw η e' i) (rawProduct η e e') := by
  have hD := (mean_pos hδ hη).le
  have hc := (cg_pos hδ hη).le
  have hJ := (endpointProduct_bounds hδ hη he he').1
  have hpath := GraphClustering.profilePaths_hasSum hc
    (he.subcritical.trans_lt hB) (he'.subcritical.trans_lt hB) (mean η) 1
  simp only [one_pow, mul_one] at hpath
  have hfull := hasSum_product hpath (hasSum_product hJ hJ)
  rw [div_mul_eq_mul_div, ← sq] at hfull
  apply HasSum.sum
  · refine (vertexProduct_bounds hδ hη he he').1.congr_fun ?_
    intro k
    simp only [Function.comp_apply, raw, mul_mul_mul_comm (Real.sqrt _) (avg η e.1 k)
      (Real.sqrt _) (avg η e'.1 k), Real.mul_self_sqrt (mass_pos hδ hη k).le]
  · refine hfull.congr_fun ?_
    rintro ⟨n,k,l⟩
    simp only [Function.comp_apply, raw, mul_pow]
    have h₁ := Real.sq_sqrt (mul_nonneg hD (pow_nonneg hc n))
    have h₂ := Real.sq_sqrt (mul_nonneg (sizeMass_nonneg hδ hη k) (sizeMass_nonneg hδ hη l))
    calc
      _ = (Real.sqrt (mean η * cg η ^ n)) ^ 2 *
          (Real.sqrt (sizeMass η k * sizeMass η l)) ^ 2 *
          (e.2.2 ^ (n + 1) * e'.2.2 ^ (n + 1)) *
          (avg η e.2.1 k * avg η e'.2.1 k * avg η e.2.1 l * avg η e'.2.1 l) := by ring
      _ = _ := by rw [h₁, h₂]; ring

private theorem interaction_lt_one (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    cg η * |e.2.2 * e'.2.2| < 1 := by
  rw [abs_mul]
  have hs := mul_nonneg (cg_pos hδ hη).le (sq_nonneg (|e.2.2| - |e'.2.2|))
  have ht := he.subcritical.trans_lt hB
  have ht' := he'.subcritical.trans_lt hB
  rw [← sq_abs] at ht ht'
  linarith only [hs, ht, ht']

/-- The lower bound of (48) for two allowed triples, including opposite signs. -/
theorem rawProduct_bound (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    vertexProduct η e e' * (1 - |e.2.2 * e'.2.2|) /
      (1 + cg η * |e.2.2 * e'.2.2|) ≤ rawProduct η e e' := by
  have hc := (cg_pos hδ hη).le
  exact GraphClustering.profileOverlap_bound (mean_pos hδ hη).le hc
    (vertexProduct_bounds hδ hη he he').2.1 (endpointProduct_sq_le hδ hη he he')
    ((mul_le_mul_of_nonneg_left (le_abs_self _) hc).trans_lt
      (interaction_lt_one hδ hη hB he he'))

omit [NeZero ℓ] in
private theorem mean_le_rate (hδ : 0 < δ) (hη : InBox δ R η) : mean η ≤ R := by
  calc
    _ ≤ ∑ i, η.1 i * R := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hη.rate_le i) (hδ.trans_le (hη.weight i)).le
    _ = _ := by rw [← Finset.sum_mul, hη.total, one_mul]

theorem rawNorm_eq (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : Admissible η τ B e) : rawNorm η e = Real.sqrt (rawProduct η e e) := by
  unfold rawNorm
  simp only [sq, (rawProduct_hasSum hδ hη hB he he).tsum_eq]

theorem rawNorm_lower (hδ : 0 < δ) (hη : InBox δ R η) (_hτ : τ < 1)
    (hB : B < 1) (he : Admissible η τ B e) : Real.exp (-R) ≤ rawNorm η e := by
  rw [rawNorm_eq hδ hη hB he]
  apply Real.le_sqrt_of_sq_le
  apply (vertexProduct_lower hδ hη he he).trans
  apply le_add_of_nonneg_right
  rw [← sq]
  exact div_nonneg (mul_nonneg (mul_nonneg (mean_pos hδ hη).le (sq_nonneg _))
    (sq_nonneg _)) (sub_nonneg.mpr (he.subcritical.trans hB.le))

theorem rawNorm_pos (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1)
    (hB : B < 1) (he : Admissible η τ B e) : 0 < rawNorm η e :=
  (Real.exp_pos _).trans_le (rawNorm_lower hδ hη hτ hB he)

theorem rawNorm_le (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1)
    (hB : B < 1) (he : Admissible η τ B e) :
    rawNorm η e ≤ Real.sqrt (16 + R * 16 / (1 - B)) := by
  rw [rawNorm_eq hδ hη hB he]
  apply Real.sqrt_le_sqrt
  apply add_le_add (vertexProduct_bounds hδ hη he he).2.2
  have hD := (mean_pos hδ hη).le
  have hR := mean_le_rate hδ hη
  have hJ := (endpointProduct_bounds hδ hη he he).2
  have ht : e.2.2 ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (he.abs_le.trans hτ.le)
  simp only [← sq]
  exact div_le_div₀ (mul_nonneg (hD.trans hR) (by norm_num))
    (mul_le_mul ((mul_le_of_le_one_right hD ht).trans hR)
      ((pow_le_pow_left₀ hJ.1 hJ.2 2).trans (by norm_num)) (sq_nonneg _) (hD.trans hR))
    (sub_pos.mpr hB) (sub_le_sub_left he.subcritical _)

/-- Normalizing the two coordinate series divides the sum by both norms. -/
theorem profileProduct_hasSum (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    HasSum (fun i => profile η e i * profile η e' i)
      (rawProduct η e e' / (rawNorm η e * rawNorm η e')) := by
  apply ((rawProduct_hasSum hδ hη hB he he').div_const _).congr_fun
  exact fun _ => div_mul_div_comm _ _ _ _

theorem profile_sq_hasSum (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1)
    (hB : B < 1) (he : Admissible η τ B e) :
    HasSum (fun i => profile η e i ^ 2) 1 := by
  have hpos := rawNorm_pos hδ hη hτ hB he
  have hprod := profileProduct_hasSum hδ hη hB he he
  have hnorm : rawNorm η e * rawNorm η e = rawProduct η e e := by
    rw [rawNorm_eq hδ hη hB he]
    exact Real.mul_self_sqrt ((rawProduct_hasSum hδ hη hB he he).nonneg fun _ =>
      mul_self_nonneg _)
  rw [← hnorm, div_self (mul_pos hpos hpos).ne'] at hprod
  simpa only [sq] using hprod

/-- The bound depends on the upper bounds for the Poisson rates, the absolute
graph interaction and the graph recovery parameter. -/
def profileMin (R τ B : ℝ) : ℝ :=
  (Real.exp (-R) ^ 2 * (1 - τ ^ 2) / 2) / (16 + R * 16 / (1 - B))

theorem profile_min_le (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1) (hB : B < 1)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    profileMin R τ B ≤ ∑' i, profile η e i * profile η e' i := by
  have hτ₀ := (abs_nonneg _).trans he.abs_le
  have hτ₂ : 0 ≤ 1 - τ ^ 2 := sub_nonneg.mpr (pow_le_one₀ hτ₀ hτ.le)
  have hx : |e.2.2 * e'.2.2| ≤ τ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul he.abs_le he'.abs_le (abs_nonneg _) hτ₀
  have hH := vertexProduct_lower hδ hη he he'
  have hden := interaction_lt_one hδ hη hB he he'
  have hc := (cg_pos hδ hη).le
  have hd : 0 < 1 + cg η * |e.2.2 * e'.2.2| := by positivity
  have h₀ : Real.exp (-R) ^ 2 * (1 - τ ^ 2) / 2 ≤ rawProduct η e e' := by
    have hn := (vertexProduct_bounds hδ hη he he').2.1
    exact (div_le_div₀ (mul_nonneg hn (hτ₂.trans (sub_le_sub_left hx 1)))
      (mul_le_mul hH (sub_le_sub_left hx 1) hτ₂ hn) hd (by linarith only [hden])).trans
      (rawProduct_bound hδ hη hB he he')
  have hR := (mean_pos hδ hη).le.trans (mean_le_rate hδ hη)
  have hM : 0 ≤ 16 + R * 16 / (1 - B) :=
    add_nonneg (by norm_num) (div_nonneg (mul_nonneg hR (by norm_num)) (sub_pos.mpr hB).le)
  have hN := rawNorm_pos hδ hη hτ hB he
  have hN' := rawNorm_pos hδ hη hτ hB he'
  have hnorm := mul_le_mul (rawNorm_le hδ hη hτ hB he)
    (rawNorm_le hδ hη hτ hB he') hN'.le (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt hM] at hnorm
  rw [(profileProduct_hasSum hδ hη hB he he').tsum_eq]
  exact div_le_div₀ ((div_nonneg (mul_nonneg (sq_nonneg _) hτ₂)
    (by norm_num : (0 : ℝ) ≤ 2)).trans h₀) h₀ (mul_pos hN hN') hnorm

/-- Last assertion of Lemma 19. The same positive constant works for every
degree law in the box and both triples at that common law. -/
theorem profile_uniform_positive (hδ : 0 < δ) (hR : 0 ≤ R)
    (hτ₀ : 0 ≤ τ) (hτ : τ < 1) (hB : B < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (η : Param ℓ), InBox δ R η →
      ∀ e e', Admissible η τ B e → Admissible η τ B e' →
      c ≤ ∑' i, profile η e i * profile η e' i := by
  refine ⟨profileMin R τ B, ?_, fun _ hη _ _ he he' => profile_min_le hδ hη hτ hB he he'⟩
  have hτ₂ := sub_pos.mpr (pow_lt_one₀ hτ₀ hτ (by decide : (2 : ℕ) ≠ 0))
  have hden := sub_pos.mpr hB
  unfold profileMin
  positivity

end GraphClustering.Degree
end
