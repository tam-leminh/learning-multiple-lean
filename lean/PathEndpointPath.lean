module

public import PathEndpointConditional

/-! The two-endpoint approximation of Appendix N, Step 5, conditional
on the actual observed path indicators, including absent edges. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {ℓ n j : ℕ} {η : Param ℓ} {δ R τ B : ℝ} {T : ℕ → ℕ → ℝ}

def pathSlot (k : Fin j) : ↥(line j) :=
  ⟨(k.castSucc,k.succ), mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩

def leftCount (hj : 0 < j) (b : ↥(line j) → Bool) :=
  bit (b (pathSlot ⟨0,hj⟩))

def rightCount (hj : 0 < j) (b : ↥(line j) → Bool) :=
  bit (b (pathSlot ⟨j-1, by omega⟩))

theorem left_count (hj : 0 < j) (b : ↥(line j) → Bool) :
    internal (line j) b 0 = leftCount hj b := by
  unfold internal
  rw [sum_eq_single (pathSlot ⟨0,hj⟩)]
  · have h : (0 : Fin (j+1)) = (pathSlot (j:=j) ⟨0,hj⟩).val.1 := rfl
    simp only [← h, true_or, true_and]
    rfl
  · intro e _ he
    obtain ⟨k, _, hk⟩ := mem_image.mp e.property
    have ha : ¬((0 : Fin (j+1)) = e.val.1 ∨ (0 : Fin (j+1)) = e.val.2) := by
      rw [← hk]
      intro hh
      apply he
      apply Subtype.ext
      rw [← hk]
      have heq : k = ⟨0,hj⟩ := by
        apply Fin.ext
        change k.val = 0
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_castSucc, Fin.val_succ] at hh
        omega
      rw [heq]
      rfl
    simp [ha]
  · simp

theorem right_count (hj : 0 < j) (b : ↥(line j) → Bool) :
    internal (line j) b (Fin.last j) = rightCount hj b := by
  unfold internal
  rw [sum_eq_single (pathSlot ⟨j-1,by omega⟩)]
  · have h : Fin.last j = (pathSlot (j:=j) ⟨j-1,by omega⟩).val.2 := by
      apply Fin.ext
      simp only [Fin.val_last, pathSlot, Fin.val_succ]
      omega
    simp only [← h, or_true, true_and]
    rfl
  · intro e _ he
    obtain ⟨k, _, hk⟩ := mem_image.mp e.property
    have ha : ¬(Fin.last j = e.val.1 ∨ Fin.last j = e.val.2) := by
      rw [← hk]
      intro hh
      apply he
      apply Subtype.ext
      rw [← hk]
      have heq : k = ⟨j-1,by omega⟩ := by
        apply Fin.ext
        change k.val = j-1
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc, Fin.val_succ] at hh
        omega
      rw [heq]
      rfl
    simp [ha]
  · simp

/-- The expectation using only the two endpoint flags, even at j = 1
when both offsets depend on the same flag. -/
def poissonEnds (η : Param ℓ) (hj : 0 < j) (b : ↥(line j) → Bool)
    (x : Fin (j+1) → Label ℓ) (T : ℕ → ℕ → ℝ) :=
  ∑' a, phi (η.2 (x 0).1) a * ∑' c, phi (η.2 (x (Fin.last j)).1) c *
    T (leftCount hj b + a) (rightCount hj b + c)

/-- This version holds for every flag pattern, without dividing by its
probability. It controls a conditional expectation on the support. -/
theorem path_given_error [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : cap δ R ≤ n) (hj : 0 < j) (hsize : j + 1 ≤ n)
    (b : ↥(line j) → Bool) (x : Fin (j+1) → Label ℓ) (hT : ∀ a c, |T a c| ≤ B) :
    |givenFlags n η τ (line j) b x 0 (Fin.last j) T - poissonEnds η hj b x T| ≤
      B * chordCoeff δ R (j+1) / n := by
  have hij : (0 : Fin (j+1)) ≠ Fin.last j := by
    rw [Ne, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    omega
  have h := endpoint_error hδ hη ht hn (by simpa using hsize) (line j) b x hij hT
  rw [left_count hj, right_count hj, Fintype.card_fin] at h
  exact h

theorem path_conditional_error [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : cap δ R ≤ n) (hj : 0 < j)
    (b : ↥(line j) → Bool) (x : Fin (j+1) → Label ℓ) (f : Fin (j+1) ↪ Fin n)
    (hp : 0 < pinned η τ (line j) b x f 0 (Fin.last j) (fun _ _ => 1))
    (hT : ∀ a c, |T a c| ≤ B) :
    |pinned η τ (line j) b x f 0 (Fin.last j) T /
      pinned η τ (line j) b x f 0 (Fin.last j) (fun _ _ => 1) - poissonEnds η hj b x T| ≤
      B * chordCoeff δ R (j+1) / n := by
  have hsize : j + 1 ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  rw [pinned_ratio hη (line_simple j) τ b x f _ _ hp]
  exact path_given_error hδ hη ht hn hj hsize b x hT

/-- The exact conditional expectation and hence the approximation
error are independent of the interior flags after fixing the endpoints. -/
theorem interior_irrelevant (n : ℕ) (η : Param ℓ) (τ : ℝ) (hj : 0 < j)
    (b b' : ↥(line j) → Bool) (x : Fin (j+1) → Label ℓ) (T : ℕ → ℕ → ℝ)
    (hl : leftCount hj b = leftCount hj b') (hr : rightCount hj b = rightCount hj b') :
    givenFlags n η τ (line j) b x 0 (Fin.last j) T =
      givenFlags n η τ (line j) b' x 0 (Fin.last j) T := by
  refine sum_congr rfl fun t _ => ?_
  have he : padded (line j) b 0 (Fin.last j) T t =
      padded (line j) b' 0 (Fin.last j) T t := by
    funext a c
    simp only [padded,left_count hj,right_count hj,hl,hr]
  rw [he]

theorem pinned_pos [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| < 1) (hn : cap δ R < n)
    (b : ↥(line j) → Bool) (x : Fin (j+1) → Label ℓ) (f : Fin (j+1) ↪ Fin n) :
    0 < pinned η τ (line j) b x f 0 (Fin.last j) (fun _ _ => 1) := by
  rw [pinned_eq η τ (line_simple j), givenFlags_one hη, mul_one]
  have hn' : 0 < (n:ℝ) :=
    ((hδ.trans_le (hη.rate (x 0).1)).trans_le
      ((hη.rate_le _).trans (le_max_right _ _))).trans hn
  have hpos (u v : Label ℓ) : 0 < rate η τ u v := by
    obtain ⟨hl,hu⟩ := abs_lt.mp ht
    refine div_pos (mul_pos (mul_pos (hδ.trans_le (hη.rate _))
      (hδ.trans_le (hη.rate _))) ?_) (mean_pos hδ hη)
    split <;> linarith
  refine mul_pos (prod_pos fun i _ => half_pos (hδ.trans_le (hη.weight _)))
    (prod_pos ?_)
  intro e _
  unfold coin
  split
  · exact div_pos (hpos _ _) hn'
  · exact sub_pos.mpr ((div_lt_one hn').mpr (((rate_range hδ hη ht.le _ _).2.trans
      (le_max_left _ _)).trans_lt hn))

/-- Every path assignment has positive probability in the strict
interaction range. No conditional probability or independence hypothesis
is needed beyond the graph model parameters. -/
theorem path_error [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| < 1) (hn : cap δ R < n) (hj : 0 < j)
    (b : ↥(line j) → Bool) (x : Fin (j+1) → Label ℓ) (f : Fin (j+1) ↪ Fin n)
    (hT : ∀ a c, |T a c| ≤ B) :
    |pinned η τ (line j) b x f 0 (Fin.last j) T /
      pinned η τ (line j) b x f 0 (Fin.last j) (fun _ _ => 1) - poissonEnds η hj b x T| ≤
      B * chordCoeff δ R (j+1) / n :=
  path_conditional_error hδ hη ht.le hn.le hj b x f (pinned_pos hδ hη ht hn b x f) hT

end GraphClustering.Path.Endpoint
end

