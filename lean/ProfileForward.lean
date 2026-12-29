module

public import ProfilePositive
public import ProfileEndpoint
public import ProfileCoefficient
public import Mathlib.Tactic.FieldSimp

/-! Appendix O, Lean Lemma 19. Forward Lipschitz bounds for the raw and normalized
profiles. The three tensor factors are the path coefficient and the two
endpoint sequences. All sums are over the entire countable index set. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

private lemma sq_diff_sum {ι : Type*} {x y : ι → ℝ}
    (hx : Summable fun i => x i ^ 2) (hy : Summable fun i => y i ^ 2) :
    Summable fun i => (x i - y i) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
    linarith only [sq_nonneg (x i + y i)]) ((hx.add hy).mul_left 2)

private lemma triple_sq_le (p p' x x' y y' : ℝ) :
    (p * (x * y) - p' * (x' * y'))^2 ≤
      3 * ((p-p')^2 * (x^2 * y^2) + p'^2 * ((x-x')^2 * y^2) +
        p'^2 * (x'^2 * (y-y')^2)) := by
  have h (a b c : ℝ) : (a+b+c)^2 ≤ 3 * (a^2+b^2+c^2) := by
    linarith only [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  convert h ((p-p') * (x*y)) (p' * ((x-x')*y)) (p' * (x'*(y-y'))) using 1 <;> ring

private lemma triple_sq_sum {p x y : ℕ → ℝ}
    (hp : Summable fun i => p i ^ 2) (hx : Summable fun i => x i ^ 2)
    (hy : Summable fun i => y i ^ 2) :
    HasSum (fun i : ℕ × ℕ × ℕ => p i.1 ^ 2 * (x i.2.1 ^ 2 * y i.2.2 ^ 2))
      ((∑' n, p n ^ 2) * ((∑' k, x k ^ 2) * ∑' l, y l ^ 2)) := by
  have hxy := hx.mul_of_nonneg hy (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  exact hp.hasSum.mul (hx.hasSum.mul hy.hasSum hxy) (hp.mul_of_nonneg hxy
    (fun _ => sq_nonneg _) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

private def row (v p x : ℕ → ℝ) : Coord → ℝ
  | .inl k => v k
  | .inr (n,k,l) => p n * (x k * x l)

private lemma sum_combined {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (Sum.elim f g) (a+b) :=
  HasSum.sum hf hg

/-- The squared distance between rows is bounded by a sum of four
products of one-dimensional second moments. -/
private lemma row_bound {v v' p p' x x' : ℕ → ℝ}
    (hv : Summable fun k => v k ^ 2) (hv' : Summable fun k => v' k ^ 2)
    (hdp : Summable fun n => (p n - p' n) ^ 2) (hp' : Summable fun n => p' n ^ 2)
    (hx : Summable fun k => x k ^ 2) (hx' : Summable fun k => x' k ^ 2) :
    (∑' i, (row v p x i - row v' p' x' i)^2) ≤
      (∑' k, (v k - v' k)^2) + 3 * (
        (∑' n, (p n - p' n)^2) * ((∑' k, x k ^ 2) * ∑' k, x k ^ 2) +
        (∑' n, p' n ^ 2) * ((∑' k, (x k - x' k)^2) * ∑' k, x k ^ 2) +
        (∑' n, p' n ^ 2) * ((∑' k, x' k ^ 2) * ∑' k, (x k - x' k)^2)) := by
  have hdv := sq_diff_sum hv hv'
  have hdx := sq_diff_sum hx hx'
  have hpath := (((triple_sq_sum (p := fun n => p n - p' n) hdp hx hx).add
    (triple_sq_sum (x := fun k => x k - x' k) hp' hdx hx)).add
    (triple_sq_sum (y := fun k => x k - x' k) hp' hx' hdx)).mul_left 3
  have h := sum_combined hdv.hasSum hpath
  have hm : ∀ i, (row v p x i - row v' p' x' i)^2 ≤
      Sum.elim (fun k => (v k - v' k)^2)
        (fun i : ℕ × ℕ × ℕ => 3 * (
          (p i.1 - p' i.1)^2 * (x i.2.1^2 * x i.2.2^2) +
          p' i.1^2 * ((x i.2.1-x' i.2.1)^2 * x i.2.2^2) +
          p' i.1^2 * (x' i.2.1^2 * (x i.2.2-x' i.2.2)^2))) i := by
    rintro (i | ⟨n,k,l⟩)
    · exact le_rfl
    · exact triple_sq_le _ _ _ _ _ _
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hm h.summable
  exact hasSum_le hm hs.hasSum h

/-- The loss from normalizing two vectors is controlled by their minimum
norm. In fact the raw squared distance is exactly the squared norm gap
plus the product of norms times the squared normalized distance. -/
private lemma normalize_bound {ι : Type*} {x y : ι → ℝ} {a b m C : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hx : HasSum (fun i => x i ^ 2) (a^2))
    (hy : HasSum (fun i => y i ^ 2) (b^2))
    (hd : Real.sqrt (∑' i, (x i - y i)^2) ≤ C) :
    Real.sqrt (∑' i, (x i / a - y i / b)^2) ≤ C / m := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  have h := (((sq_diff_sum hx.summable hy.summable).hasSum.sub
    (hx.mul_left (1 - b/a))).sub (hy.mul_left (1 - a/b))).div_const (a*b)
  have hh : HasSum (fun i => (x i / a - y i / b)^2)
      (((∑' i, (x i - y i)^2) - (a-b)^2) / (a*b)) := by
    have hid : (a-b)^2 = (1-b/a)*a^2 + (1-a/b)*b^2 := by field_simp; ring
    rw [hid, ← sub_sub]
    refine h.congr_fun ?_
    intro i
    field_simp
    ring
  obtain ⟨hC, hs⟩ := Real.sqrt_le_iff.mp hd
  rw [hh.tsum_eq, Real.sqrt_le_left (by positivity), div_pow]
  apply div_le_div₀ (sq_nonneg C) (le_trans (sub_le_self _ (sq_nonneg _)) hs) (by positivity)
  rw [sq]
  exact mul_le_mul ha hb hm.le ha'.le

private def rowConstant (L C : ℝ) : ℝ := Real.sqrt (L^2 + 3 * (16*C^2 + 8*C^2*L^2))

private lemma row_lipschitz {v v' p p' x x' : ℕ → ℝ} {L C d : ℝ} (hd : 0 ≤ d)
    (hv : Summable fun k => v k ^ 2) (hv' : Summable fun k => v' k ^ 2)
    (hx : Summable (fun k => x k ^ 2) ∧ Real.sqrt (∑' k, x k ^ 2) ≤ 2)
    (hx' : Summable (fun k => x' k ^ 2) ∧ Real.sqrt (∑' k, x' k ^ 2) ≤ 2)
    (hp' : Summable (fun n => p' n ^ 2) ∧ Real.sqrt (∑' n, p' n ^ 2) ≤ C)
    (hdv : Real.sqrt (∑' k, (v k - v' k)^2) ≤ L*d)
    (hdx : Real.sqrt (∑' k, (x k - x' k)^2) ≤ L*d)
    (hdp : Summable (fun n => (p n - p' n)^2) ∧ Real.sqrt (∑' n, (p n - p' n)^2) ≤ C*d) :
    Real.sqrt (∑' i, (row v p x i - row v' p' x' i)^2) ≤ rowConstant L C * d := by
  unfold rowConstant
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  apply (row_bound hv hv' hdp.1 hp'.1 hx.1 hx'.1).trans
  have a := (Real.sqrt_le_iff.mp hdv).2
  have b := (Real.sqrt_le_iff.mp hdp.2).2
  have c := (Real.sqrt_le_iff.mp hx.2).2
  have d' := (Real.sqrt_le_iff.mp hx'.2).2
  have e := (Real.sqrt_le_iff.mp hp'.2).2
  have f := (Real.sqrt_le_iff.mp hdx).2
  apply le_trans (b := (L*d)^2 + 3 *
    ((C*d)^2 * ((2:ℝ)^2 * 2^2) + C^2 * ((L*d)^2 * 2^2) + C^2 * (2^2 * (L*d)^2)))
  · gcongr
  · exact le_of_eq (by ring)

variable {ℓ : ℕ} [NeZero ℓ] {δ R τ B : ℝ}

private lemma raw_sq_sum (hδ : 0 < δ) {η : Param ℓ} {e : Triple ℓ}
    (hη : InBox δ R η) (hB : B < 1) (he : Admissible η τ B e) :
    HasSum (fun i => raw η e i ^ 2) (rawNorm η e ^ 2) := by
  have h : Summable (fun i => raw η e i ^ 2) := by
    simpa only [sq] using (rawProduct_hasSum hδ hη hB he he).summable
  rw [rawNorm, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  exact h.hasSum

private lemma raw_eq_row (hδ : 0 < δ) {η : Param ℓ} (hη : InBox δ R η) (e : Triple ℓ) :
    raw η e = row (vertexSeq η e) (pathCoeff η e) (endpointSeq η e) := by
  funext i
  rcases i with k | ⟨n,k,l⟩
  · rfl
  · rw [raw, row, pathCoeff, endpointSeq, endpointSeq, Real.sqrt_mul (sizeMass_nonneg hδ hη k)]
    ring

/-- Lemma 19, forward estimate before normalization. -/
theorem raw_lipschitz (hδ : 0 < δ) (hR : δ ≤ R) (hτ : τ < 1) (hB : B < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η η' : Param ℓ) (e e' : Triple ℓ),
      InBox δ R η → InBox δ R η' → Admissible η τ B e → Admissible η' τ B e' →
      Real.sqrt (∑' i, (raw η e i - raw η' e' i)^2) ≤ C * dist (η,e) (η',e') := by
  obtain ⟨L, hL, hlip⟩ := endpoint_lipschitz (ℓ := ℓ) (τ := τ) (B := B) hδ hR
  obtain ⟨C, hC, hmax, hdiff⟩ := pathCoeff_bounds (ℓ := ℓ) hδ hR hτ hB
  refine ⟨rowConstant L C, by unfold rowConstant; positivity, ?_⟩
  intro η η' e e' hη hη' he he'
  obtain ⟨hv, hx⟩ := hlip η η' e e' hη hη' he he'
  rw [raw_eq_row hδ hη, raw_eq_row hδ hη']
  exact row_lipschitz dist_nonneg (vertexSeq_bounds hδ hη he).1 (vertexSeq_bounds hδ hη' he').1
    (endpointSeq_bounds hδ hη he) (endpointSeq_bounds hδ hη' he') (hmax η' e' hη' he')
    hv hx (hdiff η e η' e' hη he hη' he')

/-- Lemma 19, Lipschitz dependence of the unit profile on the degree law
and all entries of the triple. The estimate allows either interaction sign. -/
theorem profile_lipschitz (hδ : 0 < δ) (hR : δ ≤ R) (hτ : τ < 1) (hB : B < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η η' : Param ℓ) (e e' : Triple ℓ),
      InBox δ R η → InBox δ R η' → Admissible η τ B e → Admissible η' τ B e' →
      Real.sqrt (∑' i, (profile η e i - profile η' e' i)^2) ≤ C * dist (η,e) (η',e') := by
  obtain ⟨L, hL, hlip⟩ := raw_lipschitz (ℓ := ℓ) hδ hR hτ hB
  refine ⟨L / Real.exp (-R), by positivity, ?_⟩
  intro η η' e e' hη hη' he he'
  rw [div_mul_eq_mul_div]
  exact normalize_bound (Real.exp_pos _) (rawNorm_lower hδ hη hτ hB he)
    (rawNorm_lower hδ hη' hτ hB he') (raw_sq_sum hδ hη hB he)
    (raw_sq_sum hδ hη' hB he') (hlip η η' e e' hη hη' he he')

end GraphClustering.Degree
end
