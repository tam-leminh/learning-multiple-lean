module

public import CycleMeanMatching

/-! Fixed-order pure noise remainder for Proposition 3. A permutation that
breaks a row or column match saves at least one free index. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Matrix Finset
namespace GraphClustering.Cycle

variable {n p k N D : ℕ} [NeZero k] {H : Matrix (Fin n) (Fin n) ℝ}

private abbrev Slots (k n p : ℕ) := Slot k → Fin n × Fin p

private theorem sparse_code (hs : ∀ i, (univ.filter (fun j => H i j ≠ 0)).card ≤ D)
    (hD : 1 ≤ D) :
    ∃ rank : Fin n → Fin n → Fin D, ∀ i j j', H i j ≠ 0 → H i j' ≠ 0 →
      rank i j = rank i j' → j = j' := by
  have h (i : Fin n) : Nonempty ({j : Fin n // H i j ≠ 0} ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_subtype, Fintype.card_fin]; exact hs i)
  let enc (i : Fin n) := Classical.choice (h i)
  refine ⟨fun i j => if hj : H i j ≠ 0 then enc i ⟨j, hj⟩ else ⟨0,hD⟩, ?_⟩
  intro i j j' hj hj' he
  simp only [dite_eq_left hj, dite_eq_left hj'] at he
  exact congrArg Subtype.val ((enc i).injective he)

private theorem nonzero_slots {w : Slots k n p} (hw : slotWeight H w ≠ 0)
    (i : Fin k) :
    H (w (i,false)).1 (w (i,true)).1 ≠ 0 ∧ (w (i,true)).2 = (w (i+1,false)).2 := by
  unfold slotWeight at hw
  have h := prod_ne_zero_iff.mp hw i (mem_univ i)
  split at h
  · exact ⟨left_ne_zero_of_mul h, by assumption⟩
  simp at h

private theorem row_support (hH : H.IsSymm) {w : Slots k n p} (hw : slotWeight H w ≠ 0)
    (z : Slot k) : H (w z).1 (w (rowMate z)).1 ≠ 0 := by
  rcases z with ⟨i,_|_⟩
  · exact (nonzero_slots hw i).1
  rw [hH.apply]
  exact (nonzero_slots hw i).1

private def colIdx (z : Slot k) : Fin k := if z.2 then z.1 else z.1 - 1

private theorem col_origin {w : Slots k n p} (hw : slotWeight H w ≠ 0)
    (z : Slot k) : (w z).2 = (w (colIdx z,true)).2 := by
  rcases z with ⟨i,_|_⟩
  · simpa [colIdx] using (nonzero_slots hw (i-1)).2.symm
  rfl

private theorem col_link {w : Slots k n p} (hw : slotWeight H w ≠ 0)
    (z : Slot k) : (w z).2 = (w (colMate z)).2 := by
  rcases z with ⟨i,_|_⟩
  · exact col_origin hw (i,false)
  exact (nonzero_slots hw i).2

omit [NeZero k] in
private theorem row_mismatch {x y : Slot k} (hxy : y ≠ x) (hm : y ≠ rowMate x) :
    x.1 ≠ y.1 := by
  rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;> intro h <;>
    change i = j at h <;> subst j <;> simp [rowMate] at *

private theorem col_mismatch {x y : Slot k} (hxy : y ≠ x) (hm : y ≠ colMate x) :
    colIdx x ≠ colIdx y := by
  rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;>
    simp [colMate, colIdx] at *
  · exact Ne.symm hxy
  · exact Ne.symm hm
  · intro h
    apply hm
    rw [h, sub_add_cancel]
  · exact Ne.symm hxy

/-- Omit one of the 2k origin indices. Once a row starts, its second
endpoint needs only a rank in that row's nonzero support. An additional
rank is available to recover the missing origin. -/
private theorem encode_missing (hH : H.IsSymm) (hn : n ≤ N) (hp : p ≤ N)
    {rank : Fin n → Fin n → Fin D}
    (hr : ∀ i j j', H i j ≠ 0 → H i j' ≠ 0 → rank i j = rank i j' → j = j')
    (S : Finset (Slots k n p)) (hS : ∀ w ∈ S, slotWeight H w ≠ 0)
    (q : Slot k) (b : Bool) (extra : Slots k n p → Fin D)
    (resolve : ∀ w ∈ S, ∀ v ∈ S,
      (∀ i, (i,false) ≠ q → ∀ c, (w (i,c)).1 = (v (i,c)).1) →
      (∀ i, (i,true) ≠ q → (w (i,true)).2 = (v (i,true)).2) →
      extra w = extra v →
      (∀ i, (i,false) = q → (w (i,b)).1 = (v (i,b)).1) ∧
      (∀ i, (i,true) = q → (w (i,true)).2 = (v (i,true)).2)) :
    S.card ≤ N^(2*k-1) * (D^k * D) := by
  let T := {t : Slot k // t ≠ q}
  let base (w : Slots k n p) (t : T) : Fin N :=
    if t.val.2 then Fin.castLE hp (w (t.val.1,true)).2 else Fin.castLE hn (w (t.val.1,b)).1
  let edge (w : Slots k n p) (i : Fin k) := rank (w (i,b)).1 (w (i,!b)).1
  let code (w : S) := (base w.val, edge w.val, extra w.val)
  have hinj : Function.Injective code := by
    rintro ⟨w,hw⟩ ⟨v,hv⟩ he
    change (base w, edge w, extra w) = (base v, edge v, extra v) at he
    rw [Prod.mk.injEq, Prod.mk.injEq] at he
    obtain ⟨hbase, hedge, hex⟩ := he
    have hb (i : Fin k) (hi : (i,false) ≠ q) : (w (i,b)).1 = (v (i,b)).1 :=
      Fin.castLE_injective hn (congrFun hbase ⟨(i,false),hi⟩)
    have hc (i : Fin k) (hi : (i,true) ≠ q) : (w (i,true)).2 = (v (i,true)).2 :=
      Fin.castLE_injective hp (congrFun hbase ⟨(i,true),hi⟩)
    have hrow (i : Fin k) (h : (w (i,b)).1 = (v (i,b)).1) (c : Bool) :
        (w (i,c)).1 = (v (i,c)).1 := by
      by_cases hcb : c = b
      · exact hcb ▸ h
      have hcb' : c = !b := by cases c <;> cases b <;> simp_all
      rw [hcb']
      have hleft := row_support hH (hS w hw) (i,b)
      have hright := row_support hH (hS v hv) (i,b)
      have hcode := congrFun hedge i
      unfold edge at hcode
      rw [h] at hleft hcode
      exact hr _ _ _ hleft hright hcode
    obtain ⟨hmiss, hmiss'⟩ := resolve w hw v hv (fun i hi => hrow i (hb i hi)) hc hex
    apply Subtype.ext
    change w = v
    funext z
    apply Prod.ext
    · apply hrow z.1 _ z.2
      by_cases hi : (z.1,false) = q
      · exact hmiss _ hi
      exact hb _ hi
    rw [col_origin (hS w hw), col_origin (hS v hv)]
    by_cases hi : (colIdx z,true) = q
    · exact hmiss' _ hi
    exact hc _ hi
  have hc : Fintype.card T = 2*k-1 := by
    unfold T
    change Fintype.card {t : Slot k // ¬t = q} = _
    rw [Fintype.card_subtype_compl (fun t => t = q)]
    simp [Slot, Nat.mul_comm]
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, hc,
    Fintype.card_fin] using Fintype.card_le_of_injective code hinj

private theorem pair_support_card (hH : H.IsSymm)
    (hs : ∀ i, (univ.filter (fun j => H i j ≠ 0)).card ≤ D)
    (hD : 1 ≤ D) (hn : n ≤ N) (hp : p ≤ N) (σ : IncompletePair k)
    (S : Finset (Slots k n p)) (hS : ∀ w ∈ S, slotWeight H w ≠ 0)
    (hS' : ∀ w ∈ S, slotWeight H (w ∘ σ.1) ≠ 0) :
    S.card ≤ N^(2*k-1) * (D^k * D) := by
  obtain ⟨rank, hr⟩ := sparse_code hs hD
  by_cases h : ∀ z, σ.val (rowMate z) = rowMate (σ.val z)
  · -- A lost column identification forces two distinct column origins to coincide.
    have hb : ¬∀ z, σ.val (colMate z) = colMate (σ.val z) := fun hc => σ.property ⟨h,hc⟩
    obtain ⟨z,hz⟩ := not_forall.mp hb
    let x := σ.val z
    let y := σ.val (colMate z)
    have hne : y ≠ x := by
      apply σ.val.injective.ne
      rcases z with ⟨i,_|_⟩ <;> simp [colMate]
    have hidx : colIdx x ≠ colIdx y := col_mismatch hne hz
    have he (w : Slots k n p) (hw : w ∈ S) :
        (w (colIdx x,true)).2 = (w (colIdx y,true)).2 := by
      rw [← col_origin (hS w hw), ← col_origin (hS w hw)]
      exact col_link (hS' w hw) z
    apply encode_missing hH hn hp hr S hS (colIdx y,true) false (fun _ => ⟨0,hD⟩)
    intro w hw v hv _ hc _
    refine ⟨by simp, ?_⟩
    intro i hi
    have hi' : i = colIdx y := congrArg Prod.fst hi
    rw [hi', ← he w hw, ← he v hv]
    exact hc _ (fun hij => hidx (congrArg Prod.fst hij))
  -- An extra nonzero entry of H gives a short code for another row origin.
  obtain ⟨z,hz⟩ := not_forall.mp h
  let x := σ.val z
  let y := σ.val (rowMate z)
  have hne : y ≠ x := by
    apply σ.val.injective.ne
    rcases z with ⟨i,_|_⟩ <;> simp [rowMate]
  have hidx : x.1 ≠ y.1 := row_mismatch hne hz
  have he (w : Slots k n p) (hw : w ∈ S) : H (w x).1 (w y).1 ≠ 0 :=
    row_support hH (hS' w hw) z
  apply encode_missing hH hn hp hr S hS (y.1,false) y.2 (fun w => rank (w x).1 (w y).1)
  intro w hw v hv hrow _ hcode
  refine ⟨?_, by simp⟩
  intro i hi
  have hi' : i = y.1 := congrArg Prod.fst hi
  rw [hi']
  have hx : (w x).1 = (v x).1 :=
    hrow x.1 (fun h => hidx (Prod.mk.inj h).1) x.2
  have hw' := he w hw
  change rank (w x).1 (w y).1 = rank (v x).1 (v y).1 at hcode
  rw [hx] at hcode hw'
  exact hr _ _ _ hw' (he v hv) hcode

private theorem weight_abs (hw : ∀ i j, |H i j| ≤ D) (w : Slots k n p) :
    |slotWeight H w| ≤ (D:ℝ)^k := by
  rw [slotWeight, abs_prod]
  calc
    _ ≤ ∏ _i : Fin k, (D:ℝ) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      split
      · rw [mul_one]; exact hw _ _
      rw [mul_zero, abs_zero]
      positivity
    _ = _ := by simp

/-- A full matching outside the complete-pair family loses a free
dimension. This estimate allows the row sparsity bound D to vary with n. -/
theorem incomplete_pair_bound (hH : H.IsSymm)
    (hs : ∀ i, (univ.filter (fun j => H i j ≠ 0)).card ≤ D)
    (hw : ∀ i j, |H i j| ≤ D) (hD : 1 ≤ D) (hn : n ≤ N) (hp : p ≤ N)
    (σ : IncompletePair k) :
    |pairContribution (Fin p) H H σ.1| ≤
      (D:ℝ)^(3*k+1) * (N:ℝ)^(2*k-1) / cycleScale (Fin n) (Fin p)^(2*k) := by
  let f (w : Slots k n p) := slotWeight H w * slotWeight H (w ∘ σ.1)
  let S := univ.filter (fun w => f w ≠ 0)
  have hc : (S.card:ℝ) ≤ (N:ℝ)^(2*k-1) * ((D:ℝ)^k * D) := by
    exact_mod_cast pair_support_card hH hs hD hn hp σ S
      (fun _ h => left_ne_zero_of_mul (mem_filter.mp h).2)
      (fun _ h => right_ne_zero_of_mul (mem_filter.mp h).2)
  rw [pairContribution, abs_div, abs_of_nonneg (by unfold cycleScale; positivity :
    0 ≤ cycleScale (Fin n) (Fin p)^k * cycleScale (Fin n) (Fin p)^k),
    ← pow_add, ← two_mul]
  apply div_le_div_of_nonneg_right _ (by unfold cycleScale; positivity)
  change |∑ w, f w| ≤ _
  rw [← sum_filter_ne_zero]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _w ∈ S, (D:ℝ)^k * D^k := by
      apply sum_le_sum
      intro w _
      unfold f
      rw [abs_mul]
      exact mul_le_mul (weight_abs hw w) (weight_abs hw (w ∘ σ.1)) (abs_nonneg _) (by positivity)
    _ = (S.card : ℝ) * ((D:ℝ)^k * D^k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (D:ℝ)^k * D^k)).trans_eq ?_
      rw [pow_succ, mul_comm 3 k, pow_mul (D:ℝ)]
      ring

end GraphClustering.Cycle
end
