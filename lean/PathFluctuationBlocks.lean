module

public import PathFluctuation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-!
Independent block version of Appendix N, Lean Lemma 18, Step 4. Reveal a prefix
of the blocks and integrate the remaining coordinates using an independent
copy. The prefix average has the martingale orthogonality property by
Fubini and the product law of each hybrid vector.
-/

@[expose] public section

open MeasureTheory Filter
namespace GraphClustering.Path
noncomputable section

variable {n p : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]

private def hybrid (k : ℕ) (z : (∀ i, E i) × (∀ i, E i)) (i : Fin n) : E i :=
  if i.val < k then z.1 i else z.2 i

variable (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]

private theorem hybrid_preserving (k : ℕ) :
    MeasurePreserving (hybrid k) ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable (hybrid (E := E) k) := by
    apply measurable_pi_iff.mpr
    intro i
    unfold hybrid
    by_cases h : i.val < k
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [ite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq ?_).symm⟩
  intro s hs
  let t := Finset.univ.filter (fun i : Fin n => i.val < k)
  have heq : (hybrid k) ⁻¹' (Set.univ.pi s) =
      (↑t : Set (Fin n)).pi s ×ˢ (↑tᶜ : Set (Fin n)).pi s := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, Finset.mem_coe, Finset.mem_compl, t, Finset.mem_filter,
      Finset.mem_univ, true_and, hybrid]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
    · rintro ⟨h₁,h₂⟩ i
      split
      · exact h₁ i ‹_›
      · exact h₂ i ‹_›
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), heq, Measure.prod_prod,
    Measure.pi_pi_finset, Measure.pi_pi_finset, Finset.prod_mul_prod_compl]

variable {μ}

private theorem lift_integrable {F : (∀ i, E i) → ℝ} (hf : Integrable F (Measure.pi μ)) (k : ℕ) :
    Integrable (fun z => F (hybrid k z)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  have hm := hybrid_preserving μ k
  exact Integrable.comp_measurable (g := F) (by rw [hm.map_eq]; exact hf) hm.measurable

private theorem hybrid_integral {F : (∀ i, E i) → ℝ} (hf : Integrable F (Measure.pi μ)) (k : ℕ) :
    (∫ z, F (hybrid k z) ∂(Measure.pi μ).prod (Measure.pi μ)) = ∫ x, F x ∂(Measure.pi μ) := by
  have hm := hybrid_preserving μ k
  have h : AEStronglyMeasurable F (Measure.map (hybrid k) ((Measure.pi μ).prod (Measure.pi μ))) := by
    rw [hm.map_eq]; exact hf.aestronglyMeasurable
  rw [← integral_map hm.measurable.aemeasurable h, hm.map_eq]

section Generic
variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {X Y : A → ℝ}

private theorem power_sub_le (hp : Even p) (x y : ℝ) :
    (x - y) ^ p ≤ 2 ^ (p-1) * (x ^ p + y ^ p) := by
  rw [← hp.pow_abs (x - y), ← hp.pow_abs x, ← hp.pow_abs y]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) p).trans
    (add_pow_le (abs_nonneg _) (abs_nonneg _) p)

omit [IsProbabilityMeasure ν] in
private theorem int_power_sub (hp : Even p) (hx : Measurable X) (hy : Measurable Y)
    (hx' : Integrable (fun x => X x ^ p) ν) (hy' : Integrable (fun x => Y x ^ p) ν) :
    Integrable (fun x => (X x - Y x) ^ p) ν := by
  refine ((hx'.add hy').const_mul ((2:ℝ) ^ (p - 1))).mono'
    (((hx.sub hy).pow_const p).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.pow_nonneg _)]
  exact power_sub_le hp (X x) (Y x)

private theorem int_from_power (hp : Even p) (hp0 : 0 < p) (hx : Measurable X)
    (hx' : Integrable (fun x => X x ^ p) ν) : Integrable X ν := by
  refine ((integrable_const (1:ℝ)).add hx').mono' hx.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖X x‖ ≤ 1 + X x ^ p
  rw [Real.norm_eq_abs]
  rcases le_total |X x| 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (hp.pow_nonneg _))
  · have hh := pow_le_pow_right₀ h hp0
    rw [pow_one, hp.pow_abs] at hh
    exact hh.trans (le_add_of_nonneg_left zero_le_one)

/-- Jensen's inequality for the average over the second, independent copy. -/
private theorem mean_power_le {F : A × A → ℝ} (hp : Even p) (hp0 : 0 < p)
    (hf : Measurable F) (hfp : Integrable (fun z => F z ^ p) (ν.prod ν)) :
    Integrable (fun x => (∫ y, F (x,y) ∂ν) ^ p) ν ∧
    (∫ x, (∫ y, F (x,y) ∂ν) ^ p ∂ν) ≤ ∫ z, F z ^ p ∂ν.prod ν := by
  have hi := int_from_power hp hp0 hf hfp
  have hae : ∀ᵐ x ∂ν, (∫ y, F (x,y) ∂ν) ^ p ≤ ∫ y, F (x,y) ^ p ∂ν := by
    filter_upwards [hi.prod_right_ae, hfp.prod_right_ae] with x hx hx'
    exact hp.convexOn_pow.map_integral_le (continuous_id.pow p).continuousOn
      isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _) hx hx'
  have hint : Integrable (fun x => (∫ y, F (x,y) ∂ν) ^ p) ν := by
    refine hfp.integral_prod_left.mono'
      (hf.stronglyMeasurable.integral_prod_right'.measurable.pow_const p).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.pow_nonneg _)]
    exact hx
  exact ⟨hint, (integral_mono_ae hint hfp.integral_prod_left hae).trans_eq (integral_prod _ hfp).symm⟩

end Generic

variable {G : (∀ i, E i) → ℝ} {D : Fin n → (∀ i, E i) → ℝ}

/-- Replacing just the next coordinate leaves the deleted statistic unchanged.
Each difference is therefore the difference of two deletion errors with
the same marginal distribution. -/
private theorem jump_control (hp : Even p) (hp0 : 0 < p)
    (hG : Measurable G) (hD : ∀ i, Measurable (D i))
    (hfree : ∀ i x y, (∀ j, j ≠ i → x j = y j) → D i x = D i y)
    (hd : ∀ i, Integrable (fun x => (G x - D i x) ^ p) (Measure.pi μ))
    (i : ℕ) (hi : i < n) :
    Integrable (fun z => (G (hybrid i z) - G (hybrid (i+1) z)) ^ p) ((Measure.pi μ).prod (Measure.pi μ)) ∧
    (∫ z, (G (hybrid i z) - G (hybrid (i+1) z)) ^ p ∂(Measure.pi μ).prod (Measure.pi μ)) ≤
      2 ^ p * (∫ x, (G x - D ⟨i,hi⟩ x) ^ p ∂(Measure.pi μ)) := by
  let j : Fin n := ⟨i,hi⟩
  let F k z := G (hybrid k z) - D j (hybrid k z)
  have hf (k) : Measurable (F k) := (hG.sub (hD j)).comp (hybrid_preserving μ k).measurable
  have hint (k) : Integrable (fun z => F k z ^ p) ((Measure.pi μ).prod (Measure.pi μ)) := lift_integrable (hd j) k
  have heq (z) : G (hybrid i z) - G (hybrid (i + 1) z) = F i z - F (i+1) z := by
    have he : D j (hybrid i z) = D j (hybrid (i+1) z) := by
      apply hfree
      intro k hk
      have hne : k.val ≠ i := fun h => hk (Fin.ext h)
      simp [hybrid, show k.val < i + 1 ↔ k.val < i by omega]
    unfold F
    rw [he]
    ring
  simp only [heq]
  have hs := int_power_sub hp (hf i) (hf (i+1)) (hint i) (hint (i+1))
  refine ⟨hs, ?_⟩
  have h := integral_mono hs (((hint i).add (hint (i+1))).const_mul ((2:ℝ) ^ (p-1)))
    (fun z => power_sub_le hp (F i z) (F (i+1) z))
  have hm (k) : (∫ z, F k z ^ p ∂(Measure.pi μ).prod (Measure.pi μ)) = ∫ x, (G x - D j x) ^ p ∂(Measure.pi μ) :=
    hybrid_integral (hd j) k
  rw [integral_const_mul, integral_add' (hint i) (hint (i+1)), hm, hm, ← two_mul,
    ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp0] at h
  exact h

/-- Only the deletion errors need an integrability hypothesis. Telescope
between independent copies before fixing one copy using Fubini. -/
private theorem finite_statistic_moment (hp : Even p) (hp0 : 0 < p)
    (hG : Measurable G) (hD : ∀ i, Measurable (D i))
    (hfree : ∀ i x y, (∀ j, j ≠ i → x j = y j) → D i x = D i y)
    (hd : ∀ i, Integrable (fun x => (G x - D i x) ^ p) (Measure.pi μ)) :
    Integrable (fun x => G x ^ p) (Measure.pi μ) := by
  have hg (k) : Measurable (fun z => G (hybrid k z)) :=
    hG.comp (hybrid_preserving μ k).measurable
  have ha (i : ℕ) (hi : i ≤ n) :
      Integrable (fun z => (G (hybrid i z) - G z.2) ^ p) ((Measure.pi μ).prod (Measure.pi μ)) := by
    induction i with
    | zero =>
      have hz (z : (∀ i, E i) × (∀ i, E i)) : hybrid 0 z = z.2 := by funext i; simp [hybrid]
      simp [hz, hp0.ne']
    | succ i ih =>
      have hj := (jump_control hp hp0 hG hD hfree hd i hi).1
      have ha := int_power_sub hp ((hg i).sub (hG.comp measurable_snd))
        ((hg i).sub (hg (i+1))) (ih (by omega)) hj
      refine ha.congr (Eventually.of_forall ?_)
      intro z
      simp only [Pi.sub_apply, Function.comp_apply]
      congr 1
      ring
  have he (z : (∀ i, E i) × (∀ i, E i)) : hybrid n z = z.1 := by
    funext i
    simp [hybrid, i.isLt]
  have hx := ha n le_rfl
  simp only [he] at hx
  obtain ⟨y, hy⟩ := hx.prod_left_ae.exists
  have hz := int_power_sub hp (hG.sub (show Measurable (fun _ : (∀ i, E i) => G y)
    from measurable_const))
    (show Measurable (fun _ : (∀ i, E i) => -G y) from measurable_const) hy (integrable_const _)
  simpa only [Pi.sub_apply, sub_neg_eq_add, sub_add_cancel] using hz

variable (μ) in
private def prefixMean (G : (∀ i, E i) → ℝ) (k : ℕ) (x : ∀ i, E i) : ℝ :=
  ∫ y, G (hybrid k (x,y)) ∂(Measure.pi μ)

private theorem measurable_prefix (hG : Measurable G) (k : ℕ) :
    Measurable (prefixMean μ G k) :=
  (hG.comp (hybrid_preserving μ k).measurable).stronglyMeasurable.integral_prod_right'.measurable

private theorem prefix_power (hp : Even p) (hp0 : 0 < p) (hG : Measurable G)
    (hgp : Integrable (fun x => G x ^ p) (Measure.pi μ)) (k : ℕ) :
    Integrable (fun x => prefixMean μ G k x ^ p) (Measure.pi μ) :=
  (mean_power_le hp hp0 (hG.comp (hybrid_preserving μ k).measurable) (lift_integrable hgp k)).1

/-- A prefix average paired with a function of an earlier prefix has
the same expectation as the original statistic paired with that function. -/
private theorem prefix_pair (hp : Even p) (hp0 : 0 < p) (hG : Measurable G)
    (hgp : Integrable (fun x => G x ^ p) (Measure.pi μ)) {i j : ℕ} (hij : i ≤ j) :
    (∫ x, prefixMean μ G i x ^ (p-1) * prefixMean μ G j x ∂(Measure.pi μ)) =
      ∫ x, prefixMean μ G i x ^ (p-1) * G x ∂(Measure.pi μ) := by
  have hcross := integrable_cross_power hp hp0 (measurable_prefix hG i) hG
    (prefix_power hp hp0 hG hgp i) hgp
  have hfix (x y : ∀ i, E i) : prefixMean μ G i (hybrid j (x,y)) = prefixMean μ G i x := by
    have he (z : ∀ i, E i) : hybrid i (hybrid j (x,y), z) = hybrid i (x,z) := by
      funext k
      by_cases hk : k.val < i
      · simp [hybrid, hk, hk.trans_le hij]
      · simp [hybrid, hk]
    simp [prefixMean, he]
  refine Eq.trans ?_ (hybrid_integral hcross j)
  rw [integral_prod _ (lift_integrable hcross j)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [hfix, integral_const_mul]
  rfl

private theorem prefix_orthogonal (hp : Even p) (hp0 : 0 < p) (hG : Measurable G)
    (hgp : Integrable (fun x => G x ^ p) (Measure.pi μ)) (i : ℕ) :
    (∫ x, prefixMean μ G i x ^ (p-1) *
      (prefixMean μ G (i+1) x - prefixMean μ G i x) ∂(Measure.pi μ)) = 0 := by
  have hc (j : ℕ) := integrable_cross_power hp hp0 (measurable_prefix hG i)
    (measurable_prefix hG j) (prefix_power hp hp0 hG hgp i) (prefix_power hp hp0 hG hgp j)
  simp_rw [mul_sub]
  rw [integral_sub (hc (i+1)) (hc i), prefix_pair hp hp0 hG hgp (Nat.le_succ i),
    prefix_pair hp hp0 hG hgp (le_refl i), sub_self]

private theorem prefix_jump (hp : Even p) (hp0 : 0 < p)
    (hG : Measurable G) (hD : ∀ i, Measurable (D i))
    (hfree : ∀ i x y, (∀ j, j ≠ i → x j = y j) → D i x = D i y)
    (hd : ∀ i, Integrable (fun x => (G x - D i x) ^ p) (Measure.pi μ))
    (hgp : Integrable (fun x => G x ^ p) (Measure.pi μ)) (i : ℕ) (hi : i < n) :
    (∫ x, (prefixMean μ G (i+1) x - prefixMean μ G i x) ^ p ∂(Measure.pi μ)) ≤
      2 ^ p * (∫ x, (G x - D ⟨i,hi⟩ x) ^ p ∂(Measure.pi μ)) := by
  obtain ⟨hjump, hbound⟩ := jump_control hp hp0 hG hD hfree hd i hi
  have hmeas (k) := hG.comp (hybrid_preserving μ k).measurable
  have hj := mean_power_le hp hp0 ((hmeas i).sub (hmeas (i+1))) hjump
  have hg := int_from_power hp hp0 hG hgp
  refine le_trans (le_of_eq ?_) (hj.2.trans hbound)
  apply integral_congr_ae
  filter_upwards [(lift_integrable hg i).prod_right_ae,
    (lift_integrable hg (i+1)).prod_right_ae] with x hi hj'
  simp only [Pi.sub_apply, Function.comp_apply, integral_sub hi hj', prefixMean]
  rw [← hp.pow_abs, abs_sub_comm, hp.pow_abs]

/-- Appendix N, Step 4. G is any measurable real statistic of independent
blocks, and D i ignores block i. Only deletion moments are assumed finite.
The constant depends on b alone. -/
theorem independent_deletion_bound {b : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hG : Measurable G) (hD : ∀ i, Measurable (D i))
    (hfree : ∀ i x y, (∀ j, j ≠ i → x j = y j) → D i x = D i y)
    (hd : ∀ i, Integrable (fun x => |G x - D i x| ^ (2*b)) (Measure.pi μ))
    {M : ℝ} (hbound : ∀ i, (∫ x, |G x - D i x| ^ (2*b) ∂(Measure.pi μ)) ≤ M) :
    Integrable (fun x => |G x - ∫ y, G y ∂(Measure.pi μ)| ^ (2*b)) (Measure.pi μ) ∧
    (∫ x, |G x - ∫ y, G y ∂(Measure.pi μ)| ^ (2*b) ∂(Measure.pi μ)) ≤
      ((2 * (2:ℝ) ^ (2*b)) ^ b * 2 ^ (2*b)) * (n:ℝ) ^ b * M := by
  have hp : Even (2*b) := even_two.mul_right b
  have hp0 : 0 < 2*b := by omega
  simp only [hp.pow_abs] at hd hbound ⊢
  have hgp := finite_statistic_moment hp hp0 hG hD hfree hd
  have hi := int_from_power hp hp0 hG hgp
  let m := ∫ x, G x ∂(Measure.pi μ)
  let F (x) := G x - m
  let A (i : Fin n) (x) := D i x - m
  have hm : Measurable (fun _ : (∀ i, E i) => m) := measurable_const
  have hf : Measurable F := hG.sub hm
  have ha (i) : Measurable (A i) := (hD i).sub hm
  have hfree' : ∀ i x y, (∀ j, j ≠ i → x j = y j) → A i x = A i y :=
    fun i x y he => congrArg (· - m) (hfree i x y he)
  have heq (i : Fin n) (x) : F x - A i x = G x - D i x := by unfold F A; ring
  have hd' (i : Fin n) : Integrable (fun x => (F x - A i x) ^ (2*b)) (Measure.pi μ) := by
    simp only [heq]
    exact hd i
  have hfp : Integrable (fun x => F x ^ (2*b)) (Measure.pi μ) :=
    int_power_sub hp hG hm hgp (integrable_const _)
  refine ⟨hfp, ?_⟩
  have hzero (x) : prefixMean μ F 0 x = 0 := by
    have hmix (y) : hybrid 0 (x,y) = y := by funext i; simp [hybrid]
    simp only [prefixMean, hmix, F, integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul, m, sub_self]
  have hend (x) : prefixMean μ F n x = F x := by
    have hmix (y) : hybrid n (x,y) = x := by funext i; simp [hybrid, i.isLt]
    simp [prefixMean, hmix]
  have hM : 0 ≤ M := (integral_nonneg (fun _ => hp.pow_nonneg _)).trans (hbound ⟨0,hn⟩)
  have hh := prefix_power hp hp0 hf hfp
  have hh' := measurable_prefix (μ := μ) hf
  have hinc (i : ℕ) (hi' : i < n) :
      (∫ x, (prefixMean μ F (i+1) x - prefixMean μ F i x) ^ (2*b) ∂(Measure.pi μ)) ≤
        2 ^ (2*b) * M := by
    refine (prefix_jump hp hp0 hf ha hfree' hd' hfp i hi').trans ?_
    simp only [heq]
    exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)
  have h := martingale_even_moment hb hn (prefixMean μ F) hzero hh' hh
    (fun i _ => int_power_sub hp (hh' _) (hh' _) (hh _) (hh _))
    (fun i _ => prefix_orthogonal hp hp0 hf hfp i) (by positivity) hinc
  simp only [hend] at h
  exact h.trans_eq (by ring)

private theorem markov_scale {x : ℝ} (hx : 0 < x) (b : ℕ) :
    (x ^ (-(1:ℝ) / 3)) ^ (2*b) * x ^ (-(b:ℝ)/3) = 1 / x ^ b := by
  rw [← Real.rpow_natCast _ (2*b), ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
    show -(1:ℝ) / 3 * ↑(2*b : ℕ) + -(b:ℝ)/3 = -(b:ℝ) by push_cast; ring,
    Real.rpow_neg hx.le, Real.rpow_natCast, one_div]

/-- At the paper's n^(-1/3) threshold, order 2b gives a failure probability
of order n^(-b/3) for each deterministic statistic under the comparison law. -/
theorem independent_deletion_tail {b : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hG : Measurable G) (hD : ∀ i, Measurable (D i))
    (hfree : ∀ i x y, (∀ j, j ≠ i → x j = y j) → D i x = D i y)
    (hd : ∀ i, Integrable (fun x => |G x - D i x| ^ (2*b)) (Measure.pi μ))
    {A : ℝ} (hbound : ∀ i, (∫ x, |G x - D i x| ^ (2*b) ∂(Measure.pi μ)) ≤ (A / n) ^ (2*b)) :
    (Measure.pi μ).real {x | (n:ℝ) ^ (-(1:ℝ)/3) ≤ |G x - ∫ y, G y ∂(Measure.pi μ)|} ≤
      ((2 * (2:ℝ) ^ (2*b)) ^ b * 2 ^ (2*b)) * A ^ (2*b) * (n:ℝ) ^ (-(b:ℝ)/3) := by
  obtain ⟨hi, hm⟩ := independent_deletion_bound hb hn hG hD hfree hd hbound
  let T := (n:ℝ) ^ (-(1:ℝ)/3)
  let K := (2 * (2:ℝ) ^ (2*b)) ^ b * 2 ^ (2*b)
  have hT : 0 < T := by unfold T; positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _) hi (T ^ (2*b))
  apply (mul_le_mul_iff_right₀ (show 0 < T ^ (2*b) by positivity)).mp
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
    (fun x hx => pow_le_pow_left₀ hT.le hx (2*b))) (by positivity)) (hmarkov.trans (hm.trans_eq ?_))
  calc
    _ = K * A ^ (2*b) * (1 / (n:ℝ) ^ b) := by
      rw [div_pow, show (n:ℝ) ^ (2*b) = ((n:ℝ) ^ b) ^ 2 by rw [mul_comm, pow_mul]]
      unfold K
      field_simp
    _ = _ := by
      rw [← markov_scale (Nat.cast_pos.mpr hn)]
      unfold T K
      ring

end
end GraphClustering.Path
