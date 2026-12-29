module

public import PathWalkBase
public import LocalMarginalSplit

/-! Appendix N, Step 3. Restrict the label and edge products to a
single embedded pattern. Averaging the other variables preserves the
uniform bound and the dependence on marked edges. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk

open Degree Finset
open scoped Classical

private theorem resample {I J B : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype B] (f : I ↪ J) (w : J → B → ℝ)
    (hw : ∀ j, ∑ b, w j b = 1) (F : (J → B) → ℝ) :
    (∑ x : J → B, (∏ j, w j (x j)) * F x) =
      ∑ y : I → B, (∏ i, w (f i) (y i)) *
        ∑ x : J → B, (∏ j, w j (x j)) * F (Function.extend f y x) := by
  let K := ↥((Set.range f)ᶜ : Set J)
  let e := LocalLaw.completeEmbedding f
  let g : K ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
  let h (y : I → B) (z : K → B) := F (Sum.elim y z ∘ e.symm)
  refine Eq.trans ?_ ((LocalLaw.sum_reindex e w h).trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    unfold h
    congr 2
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    cases i <;> simp
  · refine sum_congr rfl fun y _ => ?_
    refine congrArg ((∏ i, w (f i) (y i)) * ·) ?_
    refine (LocalLaw.sum_restrict g w hw (h y)).symm.trans ?_
    refine sum_congr rfl fun x _ => ?_
    unfold h
    congr 2
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [Function.comp_apply, e.symm_apply_apply]
    cases i with
    | inl i => exact (f.injective.extend_apply y x i).symm
    | inr k => exact (Function.extend_apply' (f := f) y x k.val k.property).symm

private theorem abs_avg {I : Type} [Fintype I] {w F : I → ℝ} {C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hF : ∀ i, w i ≠ 0 → |F i| ≤ C) :
    |∑ i, w i * F i| ≤ C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * C := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : w i = 0
      · simp [h]
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hF i h) (hw i)
    _ = _ := by rw [← sum_mul, ht, one_mul]

variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
    {ℓ n : ℕ} {δ R τ C : ℝ} {η : Param ℓ} {E : Finset (V × V)}
    {f : V ↪ Fin n} {M : Finset V}
    {G : (Fin n → Label ℓ) → Graph n → ℝ}

private def liftEdge (f : V ↪ Fin n) (E : Finset (V × V)) : E ↪ Edge n where
  toFun e := (f e.val.1, f e.val.2)
  inj' := by
    intro e e' h
    exact Subtype.ext (Prod.ext (f.injective (congrArg Prod.fst h))
      (f.injective (congrArg Prod.snd h)))

private def conditional (η : Param ℓ) (τ : ℝ) (f : V ↪ Fin n) (E : Finset (V × V))
    (G : (Fin n → Label ℓ) → Graph n → ℝ) (x : V → Fin ℓ) (z : V → Bool)
    (b : E → Bool) : ℝ :=
  ∑ y : Fin n → Label ℓ, (∏ v, labelWeight η (y v)) *
    let u := Function.extend f (fun v => (x v, z v)) y
    edgeAvg (edgeRate η τ u) (fun g => G u (Function.extend (liftEdge f E) b g))

omit [Fintype V] [DecidableEq V] in
private theorem upper_extend (he : ∀ e ∈ E, f e.1 < f e.2)
    {g : Graph n} (hg : Upper g) (b : E → Bool) :
    Upper (Function.extend (liftEdge f E) b g) := by
  intro v w h
  by_cases h' : ∃ i, liftEdge f E i = (v,w)
  · obtain ⟨i,hi⟩ := h'
    change (v,w).1 < (v,w).2
    rw [← hi]
    exact he i i.property
  rw [Function.extend_apply' _ _ _ h'] at h
  exact hg v w h

omit [Fintype V] [DecidableEq V] in
private theorem conditional_bound (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (he : ∀ e ∈ E, f e.1 < f e.2)
    (hG : ∀ x g, Upper g → |G x g| ≤ C) (x : V → Fin ℓ) (z : V → Bool) (b : E → Bool) :
    |conditional η τ f E G x z b| ≤ C := by
  unfold conditional
  refine abs_avg (fun y => prod_nonneg fun v _ =>
    div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num))
    (product_total (w := fun _ : Fin n => labelWeight η) (fun _ => label_total hη)) ?_
  intro y _
  let u := Function.extend f (fun v => (x v, z v)) y
  have hc (g : Graph n) : 0 ≤ ∏ e, coin (edgeRate η τ u e) (g e) := by
    refine prod_nonneg fun e _ => ?_
    have hp := rate_bounds hδ hη ht u e
    unfold coin
    split
    · exact hp.1
    · exact sub_nonneg.mpr (hp.2.trans (div_le_one_of_le₀ hn (by positivity)))
  exact abs_avg hc (product_total (w := fun e => coin (edgeRate η τ u e)) (fun _ => coin_total _))
    (fun g hg => hG u _ (upper_extend he (graph_support η τ u g hg) b))

omit [Fintype V] [DecidableEq V] in
private theorem conditional_local (he : ∀ e ∈ E, f e.1 < f e.2)
    (hloc : ∀ x g g', Upper g → Upper g' →
      (∀ e : Edge n, e.1 ∈ M.image f ∨ e.2 ∈ M.image f → g e = g' e) → G x g = G x g')
    (x : V → Fin ℓ) (z : V → Bool) (b b' : E → Bool)
    (hb : ∀ e : E, e.val.1 ∈ M ∨ e.val.2 ∈ M → b e = b' e) :
    conditional η τ f E G x z b = conditional η τ f E G x z b' := by
  unfold conditional
  refine sum_congr rfl fun y _ => ?_
  let u := Function.extend f (fun v => (x v, z v)) y
  refine congrArg (_ * ·) (sum_congr rfl fun g _ => ?_)
  by_cases hg : (∏ e, coin (edgeRate η τ u e) (g e)) = 0
  · exact (congrArg (· * G u (Function.extend (liftEdge f E) b g)) hg).trans
      (by rw [zero_mul, hg, zero_mul])
  have hu := graph_support η τ u g hg
  refine congrArg (_ * ·) (hloc u _ _ (upper_extend he hu b) (upper_extend he hu b') ?_)
  intro a ha
  by_cases h : ∃ e, liftEdge f E e = a
  · obtain ⟨e, rfl⟩ := h
    rw [(liftEdge f E).injective.extend_apply, (liftEdge f E).injective.extend_apply]
    apply hb
    change f e.val.1 ∈ M.image f ∨ f e.val.2 ∈ M.image f at ha
    simpa only [mem_image, f.injective.eq_iff, exists_eq_right] using ha
  rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]

private theorem label_average (η : Param ℓ) (F : (V → Label ℓ) → ℝ) :
    (∑ y, (∏ v, labelWeight η (y v)) * F y) =
      Pattern.average η.1 (fun x z => F (fun v => (x v, z v))) := by
  let e := Equiv.arrowProdEquivProdArrow V (fun _ => Fin ℓ) (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Pattern.average]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change (∏ v, η.1 (x v) / 2) * F (fun v => (x v, z v)) = _
  rw [prod_div_distrib, prod_const, card_univ]
  ring

omit [Fintype V] [DecidableEq V] in
private theorem rate_lift (η : Param ℓ) (τ : ℝ) (he : ∀ e ∈ E, f e.1 < f e.2)
    (x : V → Fin ℓ) (z : V → Bool) (y : Fin n → Label ℓ) (e : E) :
    edgeRate η τ (Function.extend f (fun v => (x v, z v)) y) (liftEdge f E e) =
      η.2 (x e.val.1) * η.2 (x e.val.2) / mean η / n *
        (1 + τ * (vertexSign (z e.val.1) * vertexSign (z e.val.2))) := by
  change edgeRate _ _ _ (f e.val.1, f e.val.2) = _
  simp only [edgeRate, ite_eq_left (he _ e.property), f.injective.extend_apply]
  cases z e.val.1 <;> cases z e.val.2 <;> simp [vertexSign, div_eq_mul_inv] <;> ring

private theorem avg_restrict (hη : InBox δ R η) (τ : ℝ)
    (he : ∀ e ∈ E, f e.1 < f e.2)
    (G : (Fin n → Label ℓ) → Graph n → ℝ)
    (H : (V → Fin ℓ) → (V → Bool) → (E → Bool) → ℝ) :
    avg η τ (fun u g => G u g *
      H (fun v => (u (f v)).1) (fun v => (u (f v)).2) (g ∘ liftEdge f E)) =
      Pattern.average η.1 (fun x z => ∑ b : E → Bool,
        (∏ e : E, coin (η.2 (x e.val.1) * η.2 (x e.val.2) / mean η / n *
          (1 + τ * (vertexSign (z e.val.1) * vertexSign (z e.val.2)))) (b e)) *
            (conditional η τ f E G x z b * H x z b)) := by
  unfold avg
  rw [resample f (fun _ => labelWeight η) (fun _ => label_total hη), label_average]
  congr 1
  funext x z
  let u := fun y : Fin n → Label ℓ => Function.extend f (fun v => (x v, z v)) y
  let w := fun y : Fin n → Label ℓ => ∏ v, labelWeight η (y v)
  let v := fun b : E → Bool => ∏ e : E,
    coin (η.2 (x e.val.1) * η.2 (x e.val.2) / mean η / n *
      (1 + τ * (vertexSign (z e.val.1) * vertexSign (z e.val.2)))) (b e)
  have h (y : Fin n → Label ℓ) :
      edgeAvg (edgeRate η τ (u y)) (fun g => G (u y) g *
        H x z (g ∘ liftEdge f E)) =
      ∑ b, v b * (edgeAvg (edgeRate η τ (u y))
        (fun g => G (u y) (Function.extend (liftEdge f E) b g)) * H x z b) := by
    unfold edgeAvg
    rw [resample (liftEdge f E) _ (fun _ => coin_total _)]
    refine sum_congr rfl fun b _ => ?_
    have hb (g : Graph n) : Function.extend (liftEdge f E) b g ∘ liftEdge f E = b :=
      funext ((liftEdge f E).injective.extend_apply b g)
    simp only [u, v, rate_lift η τ he, hb, sum_mul, mul_assoc]
  simp only [f.injective.extend_apply]
  change (∑ y, w y * edgeAvg (edgeRate η τ (u y)) (fun g => G (u y) g *
    H x z (g ∘ liftEdge f E))) = _
  simp_rw [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  unfold conditional
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change w y * (v b * (_ * H x z b)) = v b * ((w y * _) * H x z b)
  rw [mul_assoc (w y), mul_left_comm]

/-- The exterior labels and edges may affect the joint bounded factor.
After integrating them out only the marked pattern edges can affect it.
The traversal factors are kept inside the expectation, so the one-edge
centering cancellation still applies. -/
theorem avg_walkExpectation [NeZero ℓ]
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n)
    (f : V ↪ Fin n) (E : Finset (V × V)) (M : Finset V) (r : T → E) (A : Finset E)
    (q : (V → Fin ℓ) → (V → Bool) → T → ℝ)
    (G : (Fin n → Label ℓ) → Graph n → ℝ) (he : ∀ e ∈ E, f e.1 < f e.2)
    (hloc : ∀ x g g', Upper g → Upper g' →
      (∀ e : Edge n, e.1 ∈ M.image f ∨ e.2 ∈ M.image f → g e = g' e) → G x g = G x g')
    (hG : ∀ x g, Upper g → |G x g| ≤ C) :
    ∃ G' : (V → Fin ℓ) → (V → Bool) → (E → Bool) → ℝ,
      avg η τ (fun x g => G x g *
        (∏ e ∈ A, bit (g (edge (f e.val.1) (f e.val.2)))) *
        ∏ j, q (fun i => (x (f i)).1) (fun i => (x (f i)).2) j *
          (bit (g (edge (f (r j).val.1) (f (r j).val.2))) -
            η.2 (x (f (r j).val.1)).1 * η.2 (x (f (r j).val.2)).1 / mean η / n)) =
        Pattern.average η.1
          (Pattern.walkExpectation r A (mean η) τ (fun i => η.2 i / mean η) n q G') ∧
      (∀ x z (b b' : E → Bool), (∀ e : E, e.val.1 ∈ M ∨ e.val.2 ∈ M → b e = b' e) →
        G' x z b = G' x z b') ∧
      (∀ x z b, |G' x z b| ≤ C) := by
  refine ⟨conditional η τ f E G, ?_, conditional_local he hloc,
    conditional_bound hδ hη ht hn he hG⟩
  let H := fun (x : V → Fin ℓ) (z : V → Bool) (b : E → Bool) =>
    (∏ e ∈ A, bit (b e)) * ∏ j, q x z j *
      (bit (b (r j)) - η.2 (x (r j).val.1) * η.2 (x (r j).val.2) / mean η / n)
  have hedge (e : E) : edge (f e.val.1) (f e.val.2) = liftEdge f E e := by
    have hh := (he _ e.property).le
    rw [edge, min_eq_left hh, max_eq_right hh]
    rfl
  refine Eq.trans ?_ ((avg_restrict hη τ he G H).trans ?_)
  · congr 1
    funext x g
    simp only [hedge, H, Function.comp_apply, mul_assoc]
  · have hb (i j : Fin ℓ) : mean η * (η.2 i / mean η) * (η.2 j / mean η) =
        η.2 i * η.2 j / mean η := by
      rw [mul_div_cancel₀ _ (mean_pos hδ hη).ne', mul_div_assoc]
    congr 1
    funext x z
    simp only [Pattern.walkExpectation, Pattern.walkMoment, hb, H]
    simp only [mul_assoc]

end GraphClustering.Path.Walk
end
