module

public import LocalAtom
public import PathMatrixEdge
public import ProfileMoments

/-! Profile coordinates for the limiting marked path law. The endpoint
signs contribute one factor of the interaction per edge. Each interior
degree carries the second size bias of the rate distribution. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.LocalLaw

open Finset GraphClustering.Degree

variable {ℓ j : ℕ} {δ R : ℝ} {η : Param ℓ}

private def link (τ : ℝ) (a b : Label ℓ) : ℝ :=
  if a.2 = b.2 then 1 + τ else 1 - τ

private def spin (b : Bool) (a : Label ℓ) : ℝ := if b then sign a else 1

private theorem first_label (τ : ℝ) (b : Bool) (w : Fin ℓ → ℝ) (y : Label ℓ) :
    (∑ a : Label ℓ, w a.1 / 2 * link τ a y * spin b a) =
      (∑ i, w i) * (if b then τ else 1) * spin b y := by
  rw [Fintype.sum_prod_type, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  cases b <;> cases h : y.2 <;> simp [link, spin, sign, h] <;> ring

private theorem single_label (b : Bool) (w : Fin ℓ → ℝ) :
    (∑ a : Label ℓ, w a.1 / 2 * spin b a * spin b a) = ∑ i, w i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  cases b <;> simp [spin, sign]
  ring

private def chain (τ : ℝ) (b : Bool) (w : Fin (j+1) → Fin ℓ → ℝ)
    (x : Fin (j+1) → Label ℓ) : ℝ :=
  (∏ i, w i (x i).1 / 2) * (∏ i : Fin j, link τ (x i.castSucc) (x i.succ)) *
    spin b (x 0) * spin b (x (Fin.last j))

private theorem chain_sum (τ : ℝ) (b : Bool) (w : Fin (j+1) → Fin ℓ → ℝ) :
    (∑ x, chain τ b w x) = (∏ i, ∑ k, w i k) * (if b then τ else 1) ^ j := by
  induction j with
  | zero =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 => Label ℓ)).sum_comp, Fintype.sum_prod_type]
    simp only [chain, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.last_zero, mul_one,
      pow_zero, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fintype.sum_unique]
    exact single_label b (w 0)
  | succ j ih =>
    let v := fun i => w (Fin.succ i)
    rw [← (Fin.consEquiv (fun _ : Fin (j+2) => Label ℓ)).sum_comp, Fintype.sum_prod_type,
      sum_comm, Fin.prod_univ_succ, pow_succ]
    have step (x : Fin (j+1) → Label ℓ) :
        (∑ a, chain τ b w (Fin.cons a x)) =
          (∑ k, w 0 k) * (if b then τ else 1) * chain τ b v x := by
      let tail := (∏ i, v i (x i).1 / 2) *
        (∏ i : Fin j, link τ (x i.castSucc) (x i.succ)) * spin b (x (Fin.last j))
      calc
        _ = (∑ a : Label ℓ, w 0 a.1 / 2 * link τ a (x 0) * spin b a) * tail := by
          rw [sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [chain, Fin.prod_univ_succ]
          conv_lhs => lhs; lhs; rhs; rw [Fin.prod_univ_succ]
          simp only [Fin.castSucc_zero, Fin.castSucc_succ, ← Fin.succ_last,
            Fin.cons_zero, Fin.cons_succ, tail, v]
          ring
        _ = _ := by rw [first_label]; unfold tail chain; ring
    change (∑ x : Fin (j+1) → Label ℓ, ∑ a, chain τ b w (Fin.cons a x)) = _
    simp_rw [step]
    rw [← mul_sum, ih v]
    unfold v
    ring


def middle (η : Param ℓ) (k : ℕ) (i : Fin ℓ) : ℝ :=
  η.1 i * η.2 i ^ 2 * phi (η.2 i) k

/-- The exterior degree of an interior vertex is mixed by πᵢ yᵢ² / (D c_g). -/
def tilt (η : Param ℓ) (k : ℕ) : ℝ :=
  (∑ i, middle η k i) / (mean η * cg η)

private def endWt (η : Param ℓ) (v : Fin ℓ → ℝ) (k : ℕ) (i : Fin ℓ) : ℝ :=
  η.1 i * η.2 i * phi (η.2 i) k * v i

private def weights (η : Param ℓ) (v : Fin ℓ → ℝ) (d : Fin (j+2) → ℕ) :
    Fin (j+2) → Fin ℓ → ℝ :=
  Fin.cons (endWt η v (d 0))
    (Fin.snoc (fun i : Fin j => middle η (d i.succ.castSucc))
      (endWt η v (d (Fin.last (j+1)))))

private theorem wt_prod (η : Param ℓ) (v : Fin ℓ → ℝ) (d : Fin (j+2) → ℕ)
    (x : Fin (j+2) → Label ℓ) :
    (∏ i, weights η v d i (x i).1 / 2) =
      (∏ i, labelWeight η (x i)) * (∏ i, phi (η.2 (x i).1) (d i)) *
      (∏ i : Fin (j+1), η.2 (x i.castSucc).1 * η.2 (x i.succ).1) *
      v (x 0).1 * v (x (Fin.last (j+1))).1 := by
  have vv (f : Fin (j+2) → ℝ) :
      (∏ i, f i) = f 0 * ((∏ i : Fin j, f i.succ.castSucc) * f (Fin.last (j+1))) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_succ, Fin.succ_last]
  have ee (f : Fin (j+2) → ℝ) :
      (∏ i : Fin (j+1), f i.castSucc * f i.succ) =
        f 0 * f (Fin.last (j+1)) * ∏ i : Fin j, f i.succ.castSucc ^ 2 := by
    rw [prod_mul_distrib, Fin.prod_univ_succ]
    conv_lhs => rhs; rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, sq, prod_mul_distrib]
    ring
  rw [vv, vv (fun i => labelWeight η (x i)), vv (fun i => phi (η.2 (x i).1) (d i)),
      ee (fun i => η.2 (x i).1)]
  simp only [weights, ← Fin.succ_last, Fin.castSucc_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, middle, endWt, labelWeight,
    prod_div_distrib, prod_mul_distrib]
  ring

private theorem line_prod (η : Param ℓ) (τ : ℝ) (x : Fin (j+1) → Label ℓ) :
    (∏ e ∈ line j, rate η τ (x e.1) (x e.2)) =
    (∏ i : Fin j, η.2 (x i.castSucc).1 * η.2 (x i.succ).1) *
      (∏ i : Fin j, link τ (x i.castSucc) (x i.succ)) / mean η ^ j := by
  unfold line
  rw [prod_image (fun i _ k _ h => Fin.castSucc_injective _ (congrArg Prod.fst h))]
  simp only [rate, link, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_mul_distrib]

private theorem weighted_path (η : Param ℓ) (τ : ℝ) (b : Bool) (v : Fin ℓ → ℝ)
    (d : Fin (j+2) → ℕ) :
    (∑ x, limitMass η τ (line (j+1)) d x * (spin b (x 0) * spin b (x (Fin.last (j+1))) *
      v (x 0).1 * v (x (Fin.last (j+1))).1)) =
      (∏ i, ∑ k, weights η v d i k) * (if b then τ else 1) ^ (j+1) / mean η ^ (j+1) := by
  rw [← chain_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [limitMass, line_prod, chain, wt_prod]
  ring


private theorem single_atom (η : Param ℓ) (τ : ℝ) (d : Fin 1 → ℕ) (v : Fin ℓ → ℝ) :
    (∑ x, limitMass η τ (line 0) d x * v (x 0).1) =
      ∑ i, η.1 i * phi (η.2 i) (d 0) * v i := by
  rw [← (Fin.consEquiv (fun _ : Fin 1 => Label ℓ)).sum_comp, Fintype.sum_prod_type]
  simp only [limitMass, line_prod, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
    pow_zero, div_one, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fintype.sum_unique]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, labelWeight]
  ring

theorem atomMass_zero (η : Param ℓ) (τ : ℝ) (d : Fin 1 → ℕ) :
    atomMass η τ ⟨0,d⟩ = mass η (d 0) := by
  simpa only [atomMass, mass, mul_one] using single_atom η τ d (fun _ => 1)

variable [NeZero ℓ]

theorem atomSignal_zero (hδ : 0 < δ) (hη : InBox δ R η) (e : Triple ℓ) (d : Fin 1 → ℕ) :
    atomSignal η e ⟨0,d⟩ = atomMass η e.2.2 ⟨0,d⟩ * avg η e.1 (d 0) := by
  rw [atomMass_zero, mass_mul_avg hδ hη]
  exact single_atom η e.2.2 d e.1

theorem tilt_hasSum (hδ : 0 < δ) (hη : InBox δ R η) : HasSum (tilt η) 1 := by
  have hs := hasSum_sum (s := univ) (fun i _ =>
    (phi_hasSum (η.2 i)).mul_left (η.1 i * η.2 i ^ 2))
  have h := hs.div_const (mean η * cg η)
  have hm := (mean_pos hδ hη).ne'
  have hc := (cg_pos hδ hη).ne'
  have hden : mean η * cg η = ∑ i, η.1 i * η.2 i ^ 2 :=
    mul_div_cancel₀ _ hm
  simp only [mul_one, ← hden, div_self (mul_ne_zero hm hc)] at h
  exact h

theorem tilt_pos (hδ : 0 < δ) (hη : InBox δ R η) (k : ℕ) : 0 < tilt η k := by
  apply div_pos _ (mul_pos (mean_pos hδ hη) (cg_pos hδ hη))
  apply sum_pos _ univ_nonempty
  intro i _
  exact mul_pos (mul_pos (hδ.trans_le (hη.weight i))
    (pow_pos (hδ.trans_le (hη.rate i)) 2)) (phi_pos (hδ.trans_le (hη.rate i)) k)

theorem tilt_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (k : ℕ) : 0 ≤ tilt η k :=
  (tilt_pos hδ hη k).le

private theorem middle_sum (hδ : 0 < δ) (hη : InBox δ R η) (k : ℕ) :
    (∑ i, middle η k i) = mean η * cg η * tilt η k :=
  (mul_div_cancel₀ _ (mul_pos (mean_pos hδ hη) (cg_pos hδ hη)).ne').symm

private theorem endWt_sum (hδ : 0 < δ) (hη : InBox δ R η) (v : Fin ℓ → ℝ) (k : ℕ) :
    (∑ i, endWt η v k i) = mean η * sizeMass η (k+1) * avg η v (k+1) := by
  rw [sizeMass, mul_div_cancel₀ _ (mean_pos hδ hη).ne', mul_assoc, mass_mul_avg hδ hη, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hphi : ((k+1 : ℕ) : ℝ) * phi (η.2 i) (k+1) = η.2 i * phi (η.2 i) k := by
    rw [phi, phi, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  unfold endWt
  rw [mul_assoc (η.1 i) (η.2 i), ← hphi]
  ring

private theorem weights_sum (hδ : 0 < δ) (hη : InBox δ R η)
    (v : Fin ℓ → ℝ) (d : Fin (j+2) → ℕ) :
    (∏ i, ∑ k, weights η v d i k) =
      (mean η * sizeMass η (d 0 + 1) * avg η v (d 0 + 1)) *
      ((mean η * cg η) ^ j * (∏ i : Fin j, tilt η (d i.succ.castSucc)) *
      (mean η * sizeMass η (d (Fin.last (j+1)) + 1) * avg η v (d (Fin.last (j+1)) + 1))) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [weights, ← Fin.succ_last, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.snoc_castSucc, Fin.snoc_last, endWt_sum hδ hη, middle_sum hδ hη,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow]

theorem atomMass_succ (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ) (d : Fin (j+2) → ℕ) :
    atomMass η τ ⟨j+1,d⟩ = mean η * cg η ^ j *
      sizeMass η (d 0 + 1) * sizeMass η (d (Fin.last (j+1)) + 1) *
      ∏ i : Fin j, tilt η (d i.succ.castSucc) := by
  have h := weighted_path η τ false (fun _ => 1) d
  rw [weights_sum hδ hη] at h
  have ha (k) : avg η (fun _ => 1) k = 1 := by simp [avg, posterior_sum hδ hη]
  simp only [spin, Bool.false_eq_true, ite_false, mul_one, one_pow, ha] at h
  refine h.trans ?_
  rw [div_eq_iff (pow_ne_zero _ (mean_pos hδ hη).ne'), mul_pow, pow_succ]
  ring


theorem atomSignal_succ (hδ : 0 < δ) (hη : InBox δ R η) (e : Triple ℓ)
    (d : Fin (j+2) → ℕ) :
    atomSignal η e ⟨j+1,d⟩ = atomMass η e.2.2 ⟨j+1,d⟩ * e.2.2 ^ (j+1) *
      avg η e.2.1 (d 0 + 1) * avg η e.2.1 (d (Fin.last (j+1)) + 1) := by
  have h := weighted_path η e.2.2 true e.2.1 d
  rw [weights_sum hδ hη] at h
  simp only [spin, ite_true] at h
  rw [atomMass_succ hδ hη]
  refine h.trans ?_
  rw [div_eq_iff (pow_ne_zero _ (mean_pos hδ hη).ne'), mul_pow, pow_succ, pow_succ]
  ring

theorem atomMass_eq (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ) (a : Atom) :
    atomMass η τ a = atomMass η 0 a := by
  rcases a with ⟨_ | j, d⟩
  · rw [atomMass_zero, atomMass_zero]
  · rw [atomMass_succ hδ hη, atomMass_succ hδ hη]

theorem atomMass_pos (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ) (a : Atom) :
    0 < atomMass η τ a := by
  rcases a with ⟨_ | j, d⟩
  · rw [atomMass_zero]
    exact mass_pos hδ hη _
  · rw [atomMass_succ hδ hη]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mean_pos hδ hη) (pow_pos (cg_pos hδ hη) _))
      (sizeMass_pos hδ hη (Nat.succ_pos _))) (sizeMass_pos hδ hη (Nat.succ_pos _)))
      (prod_pos fun i _ => tilt_pos hδ hη _)

theorem atomSignal_eq (hδ : 0 < δ) (hη : InBox δ R η) (e : Triple ℓ) (a : Atom) :
    atomSignal η e a = atomMass η 0 a * response η e a := by
  rcases a with ⟨_ | j, d⟩
  · rw [atomSignal_zero hδ hη, atomMass_eq hδ hη]
    rfl
  · rw [atomSignal_succ hδ hη, atomMass_eq hδ hη]
    simp only [response, Nat.succ_ne_zero, ite_false, mul_assoc]

end GraphClustering.LocalLaw
end
