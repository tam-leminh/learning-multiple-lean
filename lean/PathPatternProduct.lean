module

public import PathPatternEdge
public import PathPatternCostAverage

/-! Appendix N, Lean Lemma 18, Step 3. The joint factor may depend arbitrarily
on the indicators incident to marks. Sum over all other edges before
taking the absolute value, retaining cancellation on single traversals. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree

namespace GraphClustering.Path.Pattern

section Independence

variable {α : Type*} [Fintype α] [DecidableEq α]
    (m : α → Prop) [DecidablePred m] (W : α → Bool → ℝ)
    (G : (α → Bool) → ℝ)

/-- Split a finite product law into its marked block and the product of the
signed one-edge means on the remaining coordinates. The unused coordinates
of the argument of G can be filled with false. -/
theorem product_split
    (hloc : ∀ b b' : α → Bool, (∀ i, m i → b i = b' i) → G b = G b') :
    (∑ b : α → Bool, G b * ∏ i, W i (b i)) =
      (∑ x : Subtype m → Bool,
        G ((Equiv.piEquivPiSubtypeProd m (fun _ => Bool)).symm (x, fun _ => false)) *
          ∏ i : Subtype m, W i (x i)) *
      ∏ i : {i // ¬ m i}, ∑ a, W i a := by
  let e := Equiv.piEquivPiSubtypeProd m (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.prod_sum (κ := fun _ => Bool),
    sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hG : G (e.symm (x,y)) = G (e.symm (x,fun _ => false)) := by
    apply hloc
    intro i hi
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  rw [hG, ← Fintype.prod_subtype_mul_prod_subtype m, mul_assoc]
  congr 1
  congr 1
  · exact prod_congr rfl fun i _ => by
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  · exact prod_congr rfl fun i _ => by
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

/-- Marked coordinates cost their absolute moments. No independence is
required between the degree functions at different marks. -/
theorem abs_product_bound {C : ℝ}
    (hloc : ∀ b b' : α → Bool, (∀ i, m i → b i = b' i) → G b = G b')
    (hG : ∀ b, |G b| ≤ C) :
    |∑ b : α → Bool, G b * ∏ i, W i (b i)| ≤
      C * ∏ i, if m i then ∑ a, |W i a| else |∑ a, W i a| := by
  rw [product_split m W G hloc, abs_mul, abs_prod,
    ← Fintype.prod_subtype_mul_prod_subtype m, ← mul_assoc]
  have h₁ : (∏ i : Subtype m, if m i then ∑ a, |W i a| else |∑ a, W i a|) =
      ∏ i : Subtype m, ∑ a, |W i a| := prod_congr rfl fun i _ => by simp [i.property]
  have h₂ : (∏ i : {i // ¬ m i}, if m i then ∑ a, |W i a| else |∑ a, W i a|) =
      ∏ i : {i // ¬ m i}, |∑ a, W i a| := prod_congr rfl fun i _ => by simp [i.property]
  rw [h₁, h₂, Fintype.prod_sum (κ := fun _ => Bool), mul_sum]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_prod]
  exact mul_le_mul_of_nonneg_right (hG _) (prod_nonneg fun _ _ => abs_nonneg _)

end Independence

/-- The indicator of an added edge may appear together with traversals.
Repeated indicators have already been collapsed by idempotence. -/
def edgeFactor (p u w : ℝ) (extra : Prop) [Decidable extra] (l : ℕ) (b : Bool) : ℝ :=
  coin (p * (1+u)) b * ((w * (if extra then bit b else 1)) * (bit b - p)^l)

theorem edgeFactor_le {p u t w C : ℝ} {n l : ℕ}
    (m extra : Prop) [Decidable m] [Decidable extra]
    (hC : 0 ≤ C) (ht : t ≤ 1) (hu : |u| ≤ t) (hc : 3 ≤ t^2 * C)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hr : p*(1+u) ≤ 1) (hc' : p ≤ (1+u)*(C/n))
    (hw : |w| ≤ t^l) (hl : 1 ≤ l ∨ extra) (hx : extra → m) :
    (if m then ∑ b, |edgeFactor p u w extra l b| else |∑ b, edgeFactor p u w extra l b|) ≤
      p*t^2 * (1+C/n) * (if m then C else 1) * (if ¬ m ∧ 2 ≤ l then 1+u else 1) := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hu
  have hu0 : 0 ≤ 1+u := by linarith [(abs_le.mp hu).1]
  have hu1 := (le_abs_self u).trans (hu.trans ht)
  have hcoin (b : Bool) : 0 ≤ coin (p*(1+u)) b := by
    cases b
    · exact sub_nonneg.mpr hr
    · exact mul_nonneg hp hu0
  have hcorr : p*t^2 ≤ p*t^2 * (1+C/n) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  by_cases hm : m
  · simp only [hm, not_true_eq_false, false_and, ite_true, ite_false, mul_one,
      edgeFactor, abs_mul (coin _ _), abs_of_nonneg (hcoin _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcorr hC)
    apply marked_edge hp hp1 hu0 hu1 hr hc
    · intro b
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw.trans (pow_le_one₀ ht0 ht))).trans ?_
      cases b <;> by_cases he : extra <;> simp [he, bit]
    · exact hl.imp_right fun he => by simp [he, bit]
  have he : ¬ extra := fun he => hm (hx he)
  have hl' := hl.resolve_right he
  simp only [hm, not_false_eq_true, true_and, ite_false, mul_one, edgeFactor, he]
  by_cases h2 : 2 ≤ l
  · simp only [h2, ite_true]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul (coin _ _), abs_of_nonneg (hcoin _)]
    exact repeated_edge hp hp1 hu0 hr hc' h2 (hw.trans (pow_le_pow_of_le_one ht0 ht h2))
  · have h1 : l = 1 := by omega
    simp only [h2, ite_false, mul_one]
    simp only [h1, pow_one] at hw ⊢
    exact (single_edge hp hu hw).trans hcorr

section Product

variable {α T : Type*} [Fintype α] [DecidableEq α] [Fintype T]

/-- A traversal index specifies a walk and a step on that walk. The map r
forgets direction and may send several traversals to the same edge. -/
def uses (r : T → α) (i : α) : Finset T := univ.filter fun j => r j = i

/-- Conditional expectation of an arbitrary product of weighted centered
traversals, indicators of added edges A, and a joint factor G. -/
def walkMoment (r : T → α) (A : Finset α) (p u : α → ℝ) (q : T → ℝ)
    (G : (α → Bool) → ℝ) : ℝ :=
  ∑ b : α → Bool, (∏ i, coin (p i * (1+u i)) (b i)) *
    (G b * (∏ i ∈ A, bit (b i)) * ∏ j, q j * (bit (b (r j)) - p (r j)))

theorem walkMoment_eq (r : T → α) (A : Finset α) (p u : α → ℝ) (q : T → ℝ)
    (G : (α → Bool) → ℝ) :
    walkMoment r A p u q G =
      ∑ b : α → Bool, G b * ∏ i, edgeFactor (p i) (u i)
        (∏ j ∈ uses r i, q j) (i ∈ A) (uses r i).card (b i) := by
  unfold walkMoment
  refine sum_congr rfl fun b _ => ?_
  have h (i : α) : (∏ j ∈ uses r i, q j * (bit (b (r j)) - p (r j))) =
      (∏ j ∈ uses r i, q j) * (bit (b i) - p i)^(uses r i).card := by
    rw [prod_mul_distrib, ← prod_const]
    congr 1
    exact prod_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  have hh := Finset.prod_fiberwise univ r (fun j => q j * (bit (b (r j)) - p (r j)))
  change (∏ i, ∏ j ∈ uses r i, q j * (bit (b (r j)) - p (r j))) = _ at hh
  rw [prod_congr rfl (fun i _ => h i), prod_mul_distrib] at hh
  rw [← hh]
  simp only [edgeFactor, prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter]
  ring

theorem walkMoment_le {r : T → α} {A : Finset α} {p u : α → ℝ} {q : T → ℝ}
    {G : (α → Bool) → ℝ} {t C : ℝ} {n : ℕ} (m : α → Prop) [DecidablePred m]
    (hC : 0 ≤ C) (ht : t ≤ 1) (hc : 3 ≤ t^2 * C)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hu : ∀ i, |u i| ≤ t)
    (hr : ∀ i, p i * (1+u i) ≤ 1) (hc' : ∀ i, p i ≤ (1+u i)*(C/n))
    (hq : ∀ j, |q j| ≤ t) (hcov : ∀ i, (∃ j, r j = i) ∨ i ∈ A)
    (ha : ∀ i ∈ A, m i)
    (hloc : ∀ b b' : α → Bool, (∀ i, m i → b i = b' i) → G b = G b')
    (hG : ∀ b, |G b| ≤ C) :
    |walkMoment r A p u q G| ≤ C * ∏ i, p i*t^2 * (1+C/n) * (if m i then C else 1) *
      (if ¬ m i ∧ 2 ≤ (uses r i).card then 1+u i else 1) := by
  rw [walkMoment_eq]
  refine (abs_product_bound m _ G hloc hG).trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · split
    · exact sum_nonneg fun _ _ => abs_nonneg _
    · exact abs_nonneg _
  apply edgeFactor_le _ _ hC ht (hu i) hc (hp i) (hp1 i) (hr i) (hc' i) _ _ (ha i)
  · rw [abs_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hq j
  · exact (hcov i).imp_left fun ⟨j,hj⟩ =>
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩

/-- Flatten an actual family of walks with step sets L k. An edge added
by several deletion factors contributes just one Bernoulli indicator, even
when some walks also traverse this edge. -/
theorem walkMoment_family {K : Type*} [Fintype K]
    {L : K → Type*} [∀ k, Fintype (L k)]
    (r : ∀ k, L k → α) (A : K → Finset α) (p u : α → ℝ)
    (q : ∀ k, L k → ℝ) (G : K → (α → Bool) → ℝ) :
    walkMoment (fun j : Sigma L => r j.1 j.2) (univ.biUnion A)
      p u (fun j => q j.1 j.2) (fun b => ∏ k, G k b) =
      ∑ b : α → Bool, (∏ i, coin (p i * (1+u i)) (b i)) *
        ∏ k, G k b * (∏ i ∈ A k, bit (b i)) *
          ∏ j, q k j * (bit (b (r k j)) - p (r k j)) := by
  unfold walkMoment
  refine sum_congr rfl fun b _ => ?_
  have hind : (∏ i ∈ univ.biUnion A, bit (b i)) = ∏ k, ∏ i ∈ A k, bit (b i) := by
    by_cases h : ∀ k, ∀ i ∈ A k, b i = true
    · rw [prod_eq_one (fun i hi => by
        obtain ⟨k, _, hk⟩ := mem_biUnion.mp hi
        simp [bit, h k i hk])]
      exact (prod_eq_one fun k _ => prod_eq_one fun i hi => by simp [bit, h k i hi]).symm
    · push Not at h
      obtain ⟨k,i,hi,hb⟩ := h
      have hz : bit (b i) = 0 := by simp [bit, hb]
      exact (prod_eq_zero (mem_biUnion.mpr ⟨k, mem_univ _, hi⟩) hz).trans
        (prod_eq_zero (mem_univ k) (prod_eq_zero hi hz)).symm
  rw [hind, Fintype.prod_sigma]
  simp only [prod_mul_distrib]

end Product

section Embedding

variable {V I T : Type*} [DecidableEq V] [Fintype T]
    {E : Finset (V × V)} {M : Finset V} {r : T → E}
    {D τ t C : ℝ} {h : I → ℝ} {n : ℕ}

/-- The sign interaction survives only on unmarked repeated edges. -/
def repeatedUnmarked (M : Finset V) (r : T → E) : Finset (V × V) :=
  E.filter fun e => ¬ (e.1 ∈ M ∨ e.2 ∈ M) ∧
    2 ≤ (uses (fun j => (r j).val) e).card

theorem repeatedUnmarked_subset (M : Finset V) (r : T → E) : repeatedUnmarked M r ⊆ E :=
  filter_subset _ _

theorem mem_repeatedUnmarked (e : E) :
    e.val ∈ repeatedUnmarked M r ↔
      ¬ (e.val.1 ∈ M ∨ e.val.2 ∈ M) ∧ 2 ≤ (uses r e).card := by
  have h : uses (fun j => (r j).val) e.val = uses r e := by
    ext j
    simp only [uses, mem_filter, mem_univ, true_and, Subtype.ext_iff]
  simp [repeatedUnmarked, h, e.property]

def walkExpectation (r : T → E) (A : Finset E) (D τ : ℝ) (h : I → ℝ) (n : ℕ)
    (q : (V → I) → (V → Bool) → T → ℝ)
    (G : (V → I) → (V → Bool) → (E → Bool) → ℝ)
    (x : V → I) (z : V → Bool) : ℝ :=
  walkMoment r A
    (fun e => D * h (x e.val.1) * h (x e.val.2) / n)
    (fun e => τ * (vertexSign (z e.val.1) * vertexSign (z e.val.2)))
    (q x z) (G x z)

private theorem rate_control (d : ℝ) {u : ℝ} (hC : 0 ≤ C)
    (hn : 0 < n) (hn' : 2*C ≤ n) (hu : |u| ≤ 1) (hc : d ≤ (1-|u|)*C) :
    d/n ≤ 1 ∧ d/n * (1+u) ≤ 1 ∧ d/n ≤ (1+u)*(C/n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : d ≤ C := hc.trans (mul_le_of_le_one_left hC (by simp))
  refine ⟨(div_le_one hn0).mpr (by linarith), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_one hn0]
    exact (mul_le_mul hd' (show 1+u ≤ 2 by linarith [(abs_le.mp hu).2])
      (by linarith [(abs_le.mp hu).1]) hC).trans (by linarith)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (hc.trans (mul_le_mul_of_nonneg_right (by linarith [neg_le_abs u]) hC)) hn0.le

/-- The single-edge estimates give precisely the conditional hypothesis
used in the sign and propensity averages. C controls the joint factor, the
cost of a mark, and the relative correction on repeated edges. -/
theorem walk_edge_bound {A : Finset E}
    {q : (V → I) → (V → Bool) → T → ℝ}
    {G : (V → I) → (V → Bool) → (E → Bool) → ℝ}
    (hD : 0 ≤ D) (hh : ∀ i, 0 ≤ h i) (ht : t ≤ 1) (hτ : |τ| ≤ t)
    (hC : 0 ≤ C) (hc : 3 ≤ t^2*C) (hbase : ∀ i j, D*h i*h j ≤ (1-|τ|)*C)
    (hn : 0 < n) (hn' : 2*C ≤ n)
    (hq : ∀ x z j, |q x z j| ≤ t)
    (hcov : ∀ e, (∃ j, r j = e) ∨ e ∈ A)
    (ha : ∀ e ∈ A, e.val.1 ∈ M ∨ e.val.2 ∈ M)
    (hloc : ∀ x z (b b' : E → Bool),
      (∀ e, e.val.1 ∈ M ∨ e.val.2 ∈ M → b e = b' e) → G x z b = G x z b')
    (hG : ∀ x z b, |G x z b| ≤ C) :
    EdgeBound E M (repeatedUnmarked M r) (fun i => t * Real.sqrt D * h i) C τ n
      (walkExpectation r A D τ h n q G) := by
  intro x z
  let p (e : E) := D * h (x e.val.1) * h (x e.val.2) / n
  let u (e : E) := τ * (vertexSign (z e.val.1) * vertexSign (z e.val.2))
  have hd (e : E) := mul_nonneg (mul_nonneg hD (hh (x e.val.1))) (hh (x e.val.2))
  have hp (e : E) : 0 ≤ p e := div_nonneg (hd e) (by positivity)
  have hu (e : E) : |u e| = |τ| := by
    unfold u
    cases z e.val.1 <;> cases z e.val.2 <;> simp [vertexSign]
  have hr (e : E) := rate_control (D * h (x e.val.1) * h (x e.val.2)) hC hn hn'
    ((hu e).le.trans (hτ.trans ht))
    (by rw [hu]; exact hbase _ _)
  refine (walkMoment_le (fun e : E => e.val.1 ∈ M ∨ e.val.2 ∈ M)
    hC ht hc hp (fun e => (hr e).1) (fun e => (hu e).le.trans hτ)
    (fun e => (hr e).2.1) (fun e => (hr e).2.2) (hq x z) hcov ha (hloc x z) (hG x z)).trans_eq ?_
  rw [prod_subtype E (p := fun e => e ∈ E) (fun _ => Iff.rfl)]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  have he : p e * t^2 =
      t * Real.sqrt D * h (x e.val.1) * (t * Real.sqrt D * h (x e.val.2)) / n := by
    unfold p
    rw [show t * Real.sqrt D * h (x e.val.1) * (t * Real.sqrt D * h (x e.val.2)) =
      D * h (x e.val.1) * h (x e.val.2) * t^2 from by
        conv_rhs => rw [← Real.mul_self_sqrt hD]
        ring, div_mul_eq_mul_div]
  simp only [he, mem_repeatedUnmarked, u]

end Embedding

/-- Outside indicators and additional finite randomness can be averaged
after the estimate. Their law may depend on the propensity and sign labels. -/
theorem EdgeBound.mix {V I Ω : Type*} [DecidableEq V] [Fintype Ω]
    {E U : Finset (V × V)} {M : Finset V} {a : I → ℝ} {C τ : ℝ} {n : ℕ}
    {F : Ω → (V → I) → (V → Bool) → ℝ}
    (h : ∀ ω, EdgeBound E M U a C τ n (F ω))
    {ρ : (V → I) → (V → Bool) → Ω → ℝ}
    (hρ : ∀ x z ω, 0 ≤ ρ x z ω) (hs : ∀ x z, ∑ ω, ρ x z ω = 1) :
    EdgeBound E M U a C τ n (fun x z => ∑ ω, ρ x z ω * F ω x z) := by
  intro x z
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs =>
    rw [← one_mul (_ * _)]
    lhs
    rw [← hs x z]
  rw [sum_mul]
  refine sum_le_sum fun ω _ => ?_
  rw [abs_mul, abs_of_nonneg (hρ x z ω)]
  exact mul_le_mul_of_nonneg_left (h ω x z) (hρ x z ω)

end GraphClustering.Path.Pattern
end
