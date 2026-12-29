module

public import ProfileDefs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp

/-! Appendix O, Lean Lemma 19. Uniform control of all path length coefficients. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Degree

variable {ℓ : ℕ} {δ R τ B : ℝ}

def pathCoeff (η : Param ℓ) (e : Triple ℓ) (j : ℕ) : ℝ :=
  Real.sqrt (mean η * cg η ^ j) * e.2.2 ^ (j + 1)

private def ampRate (z : Param ℓ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (mean z.1) * z.2, Real.sqrt (cg z.1) * z.2)

private theorem ampRate_lipschitz [NeZero ℓ] (hδ : 0 < δ) (hτ : τ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : Param ℓ) (e : Triple ℓ) (η' : Param ℓ) (e' : Triple ℓ),
      InBox δ R η → Admissible η τ B e → InBox δ R η' → Admissible η' τ B e' →
      dist (ampRate (η,e.2.2)) (ampRate (η',e'.2.2)) ≤ K * dist (η,e) (η',e') := by
  let lo : Param ℓ × ℝ := ((fun _ => δ, fun _ => δ), -1)
  let hi : Param ℓ × ℝ := ((1, fun _ => R), 1)
  have hmem (η : Param ℓ) (e : Triple ℓ) (hη : InBox δ R η) (he : Admissible η τ B e) :
      (η,e.2.2) ∈ Set.Icc lo hi := by
    have ht := abs_le.mp (he.abs_le.trans hτ.le)
    exact ⟨⟨⟨hη.weight, hη.rate⟩, ht.1⟩, ⟨hη.weight_le, hη.rate_le⟩, ht.2⟩
  have hloc : LocallyLipschitzOn (Set.Icc lo hi) ampRate := by
    intro z hz
    have hw (i : Fin ℓ) : 0 < z.1.1 i := hδ.trans_le (hz.1.1.1 i)
    have hr (i : Fin ℓ) : 0 < z.1.2 i := hδ.trans_le (hz.1.1.2 i)
    have hD : 0 < mean z.1 := Finset.sum_pos (fun i _ => mul_pos (hw i) (hr i))
      Finset.univ_nonempty
    have hc : 0 < cg z.1 := div_pos
      (Finset.sum_pos (fun i _ => mul_pos (hw i) (pow_pos (hr i) 2)) Finset.univ_nonempty) hD
    have hm : ContDiffAt ℝ 1 (fun w : Param ℓ × ℝ => mean w.1) z := by
      unfold mean
      fun_prop
    have hc' : ContDiffAt ℝ 1 (fun w : Param ℓ × ℝ => cg w.1) z :=
      ContDiffAt.div (by fun_prop) hm hD.ne'
    have hdiff : ContDiffAt ℝ 1 ampRate z :=
      ContDiffAt.prodMk ((hm.sqrt hD.ne').mul (by fun_prop))
        ((hc'.sqrt hc.ne').mul (by fun_prop))
    obtain ⟨K, s, hs, hK⟩ := hdiff.exists_lipschitzOnWith
    exact ⟨K, s, nhdsWithin_le_nhds hs, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨K, K.coe_nonneg, fun η e η' e' hη he hη' he' => ?_⟩
  refine (hK.dist_le_mul _ (hmem _ _ hη he) _ (hmem _ _ hη' he')).trans
    (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simp only [Prod.dist_eq]
  exact max_le_max le_rfl ((le_max_right _ _).trans (le_max_right _ _))

private theorem ampRate_props [NeZero ℓ] (hδ : 0 < δ) (hτ : τ < 1)
    (η : Param ℓ) (e : Triple ℓ) (hη : InBox δ R η) (he : Admissible η τ B e) :
    (ampRate (η,e.2.2)).1 ^ 2 ≤ R ∧ (ampRate (η,e.2.2)).2 ^ 2 ≤ B ∧
    ∀ j, pathCoeff η e j = (ampRate (η,e.2.2)).1 * (ampRate (η,e.2.2)).2 ^ j := by
  have hD := (mean_pos hδ hη).le
  have hc := (cg_pos hδ hη).le
  simp only [ampRate, mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hc]
  refine ⟨?_, he.subcritical, ?_⟩
  · have ht : e.2.2 ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (he.abs_le.trans hτ.le)
    apply (mul_le_of_le_one_right hD ht).trans
    simpa [mean, ← Finset.sum_mul, hη.total] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (hη.rate_le i) (hδ.le.trans (hη.weight i)))
  intro j
  have hp : Real.sqrt (cg η ^ j) = Real.sqrt (cg η) ^ j := by
    conv_lhs => rw [← Real.sq_sqrt hc, ← pow_mul, mul_comm, pow_mul]
    exact Real.sqrt_sq (by positivity)
  rw [pathCoeff, Real.sqrt_mul hD, hp, pow_succ]
  ring

/-- The squared distance between two geometric sequences has a closed form.
In particular, no path length cutoff enters the Lipschitz bound. -/
private theorem geometric_difference {x y : ℝ} (hB : B < 1)
    (hx : x ^ 2 ≤ B) (hy : y ^ 2 ≤ B) :
    HasSum (fun j : ℕ => (x^j - y^j)^2)
      ((x-y)^2*(1+x*y)/((1-x^2)*(1-y^2)*(1-x*y))) ∧
    (x-y)^2*(1+x*y)/((1-x^2)*(1-y^2)*(1-x*y)) ≤ (x-y)^2 * 2 / (1-B)^3 := by
  have hxy : |x*y| ≤ B := by
    rw [abs_le]
    constructor <;> linarith only [hx, hy, sq_nonneg (x-y), sq_nonneg (x+y)]
  have hx1 := hx.trans_lt hB
  have hy1 := hy.trans_lt hB
  have hxy' := (le_abs_self _).trans hxy
  have hxy1 := hxy'.trans_lt hB
  constructor
  · have hs : HasSum (fun j : ℕ => (x^j-y^j)^2)
        ((1-x^2)⁻¹ + (1-y^2)⁻¹ - 2*(1-x*y)⁻¹) := by
      refine (((hasSum_geometric_of_lt_one (sq_nonneg x) hx1).add
        (hasSum_geometric_of_lt_one (sq_nonneg y) hy1)).sub
          ((hasSum_geometric_of_abs_lt_one (hxy.trans_lt hB)).mul_left 2)).congr_fun ?_
      intro j
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 j, pow_mul, pow_mul]
      ring
    have he : (1-x^2)⁻¹ + (1-y^2)⁻¹ - 2*(1-x*y)⁻¹ =
        (x-y)^2*(1+x*y)/((1-x^2)*(1-y^2)*(1-x*y)) := by
      have := sub_pos.mpr hx1
      have := sub_pos.mpr hy1
      have := sub_pos.mpr hxy1
      field_simp
      ring
    rwa [he] at hs
  · have hh := sub_pos.mpr hB
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
      (by positivity)
    rw [pow_succ, sq]
    exact mul_le_mul
      (mul_le_mul (sub_le_sub_left hx _) (sub_le_sub_left hy _) hh.le (sub_pos.mpr hx1).le)
      (sub_le_sub_left hxy' _) hh.le
      (mul_nonneg (sub_pos.mpr hx1).le (sub_pos.mpr hy1).le)

private theorem geometric_diff_bound {a b x y u : ℝ} (hB : B < 1)
    (hx : x ^ 2 ≤ B) (hy : y ^ 2 ≤ B) (hb : b ^ 2 ≤ R)
    (ha : |a-b| ≤ u) (hr : |x-y| ≤ u) :
    Summable (fun j : ℕ => (a*x^j - b*y^j)^2) ∧
    (∑' j : ℕ, (a*x^j - b*y^j)^2) ≤ (2 / (1-B) + 4 * R / (1-B)^3) * u^2 := by
  have hpt (j : ℕ) : (a*x^j - b*y^j)^2 ≤
      2 * (a-b)^2 * (x^2)^j + 2 * b^2 * (x^j-y^j)^2 := by
    rw [← pow_mul, mul_comm 2 j, pow_mul]
    linarith only [sq_nonneg ((a-b)*x^j - b*(x^j-y^j))]
  obtain ⟨hs, hl⟩ := geometric_difference hB hx hy
  have hmajor := ((hasSum_geometric_of_lt_one (sq_nonneg x) (hx.trans_lt hB)).mul_left
    (2*(a-b)^2)).add (hs.mul_left (2*b^2))
  have hs' := Summable.of_nonneg_of_le (fun j => sq_nonneg _) hpt hmajor.summable
  refine ⟨hs', (hs'.tsum_le_tsum hpt hmajor.summable).trans (hmajor.tsum_eq.le.trans ?_)⟩
  have hd := sub_pos.mpr hB
  have ha' : (a-b)^2 ≤ u^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hr' : (x-y)^2 ≤ u^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h₁ : 2 * (a-b)^2 * (1-x^2)⁻¹ ≤ 2*u^2/(1-B) := by
    rw [← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) (by linarith) hd (sub_le_sub_left hx _)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*b^2 by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr' (by norm_num : (0:ℝ) ≤ 2))
      (pow_nonneg hd.le 3)) (show 0 ≤ 2*b^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ u^2 * 2 / (1-B)^3)
  exact (add_le_add le_rfl (h₃.trans h₄)).trans_eq (by ring)

/-- Uniform norm and Lipschitz estimates for the coefficients in (35). -/
theorem pathCoeff_bounds [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) (hτ : τ < 1)
    (hB : B < 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (η : Param ℓ) (e : Triple ℓ), InBox δ R η → Admissible η τ B e →
        Summable (fun j => pathCoeff η e j ^ 2) ∧
        Real.sqrt (∑' j, pathCoeff η e j ^ 2) ≤ C) ∧
      ∀ (η : Param ℓ) (e : Triple ℓ) (η' : Param ℓ) (e' : Triple ℓ),
        InBox δ R η → Admissible η τ B e → InBox δ R η' → Admissible η' τ B e' →
        Summable (fun j => (pathCoeff η e j - pathCoeff η' e' j)^2) ∧
        Real.sqrt (∑' j, (pathCoeff η e j - pathCoeff η' e' j)^2) ≤
          C * dist (η,e) (η',e') := by
  obtain ⟨K, hK, hLip⟩ := ampRate_lipschitz (ℓ := ℓ) (R := R) (B := B) hδ hτ
  let M := 2 / (1-B) + 4 * R / (1-B)^3
  have hd := sub_pos.mpr hB
  have hR0 := hδ.trans_le hR
  refine ⟨Real.sqrt (R/(1-B)) + Real.sqrt M * K, by positivity, ?_, ?_⟩
  · intro η e hη he
    obtain ⟨ha, hx, hcoeff⟩ := ampRate_props hδ hτ η e hη he
    let a := (ampRate (η,e.2.2)).1
    let x := (ampRate (η,e.2.2)).2
    have hs : HasSum (fun j => pathCoeff η e j ^ 2) (a^2/(1-x^2)) := by
      rw [div_eq_mul_inv]
      refine ((hasSum_geometric_of_lt_one (sq_nonneg x) (hx.trans_lt hB)).mul_left
        (a^2)).congr_fun ?_
      intro j
      rw [hcoeff, mul_pow, ← pow_mul, mul_comm j, pow_mul]
    refine ⟨hs.summable, ?_⟩
    rw [hs.tsum_eq]
    exact (Real.sqrt_le_sqrt (div_le_div₀ hR0.le ha hd (sub_le_sub_left hx _))).trans
      (le_add_of_nonneg_right (by positivity))
  intro η e η' e' hη he hη' he'
  obtain ⟨_, hx, hcoeff⟩ := ampRate_props hδ hτ η e hη he
  obtain ⟨hb, hy, hcoeff'⟩ := ampRate_props hδ hτ η' e' hη' he'
  have h := hLip η e η' e' hη he hη' he'
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
  obtain ⟨ha, hr⟩ := max_le_iff.mp h
  have hbound := geometric_diff_bound hB hx hy hb ha hr
  simp_rw [hcoeff, hcoeff']
  refine ⟨hbound.1, (Real.sqrt_le_sqrt hbound.2).trans ?_⟩
  have hM : 0 ≤ M := by unfold M; positivity
  rw [Real.sqrt_mul hM, Real.sqrt_sq (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) dist_nonneg

end GraphClustering.Degree
end
