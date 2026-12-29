module

public import CycleComputeCosts

/-! Lemma 31. Evaluating the two Wick-corrected factors, using three nested scalar tables for the numerator and a nine-variable table for the reciprocal. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {Ω : Type} {S : Set (Ω → ℝ)} {B : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {b : ℕ}


omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem fits_diagH (κ : Type) [DecidableEq κ] (H : Ω → Matrix ι ι ℝ)
    (hH : ∀ i j, Fits S 0 (fun x => H x i j))
    (i j : ι ⊕ κ) : Fits S 0 (fun x => diagH κ (H x) i j) := by
  cases i <;> cases j
  · exact hH _ _
  all_goals exact Fits.const S _

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem fits_mirror (y : Ω → ι × κ → ℝ) (hy : ∀ e, Fits S b (fun x => y x e)) (i j : ι ⊕ κ) :
    Fits S b (fun x => mirror (y x) (i,j)) := by
  cases i <;> cases j
  · exact (Fits.const S 0).mono (Nat.zero_le _)
  · exact hy _
  · exact hy _
  · exact (Fits.const S 0).mono (Nat.zero_le _)

theorem fits_shifted (H : Ω → Matrix ι ι ℝ) (y : Ω → ι × κ → ℝ)
    (hB : 10 ≤ B) (hα : Fintype.card (ι ⊕ κ) ≤ B)
    (hH : ∀ i j, Fits S 0 (fun x => H x i j))
    (hy : ∀ e, Fits S b (fun x => y x e)) (hb : b+2 ≤ B)
    (u v : ℝ) (i j : ι ⊕ κ) :
    Fits S (B^3) (fun x => shifted (H x) (y x) u v i j) := by
  exact fits_matrix_product (fun x => diagH κ (H x))
    (fun x => Matrix.of (fun i j => (mirror (y x) + u • leftMark + v • rightMark :
      Marks ι κ → ℝ) (i,j))) hB hα
    (fun i j => (fits_diagH κ H hH i j).mono (Nat.zero_le _))
    (fun i j => (((fits_mirror y hy i j).add (Fits.const S _)).add (Fits.const S _)).mono
      (by omega)) i j

theorem fits_W_num (H : Ω → Matrix ι ι ℝ) (y : Ω → ι × κ → ℝ)
    (hB : 10 ≤ B) (hα : 2 * (Fintype.card ι + Fintype.card κ) ≤ B)
    (hH : ∀ i j, Fits S 0 (fun x => H x i j))
    (hy : ∀ e, Fits S b (fun x => y x e)) (hb : b+2 ≤ B)
    (n : ℕ) (hn : n+1 ≤ B) : Fits S (B^16) (fun x => W (y x) (num κ (H x) n)) := by
  have hd : Fintype.card (ι ⊕ κ) ≤ B := by rw [Fintype.card_sum]; omega
  have hc : (univ : Finset (Fin (n+1))).card ≤ B := by simpa using hn
  simp only [W_num]
  refine Fits.mono (b := B^16) (a := B^12) ?_
    (Nat.pow_le_pow_right (by omega) (by decide))
  refine fits_weighted_one _ _ _ (e := 10) hB (by simpa using hn) ?_
  intro j _
  refine fits_weighted_one _ _ _ (e := 8) hB hc ?_
  intro z _
  refine fits_weighted_one _ _ _ (e := 6) hB hc ?_
  intro t _
  exact fits_numerator (fun x => shifted (H x) (y x) z.val t.val) hB hd
    (fits_shifted H y hB hd hH hy hb _ _) n (by omega)

theorem fits_W_den (H : Ω → Matrix ι ι ℝ) (y : Ω → ι × κ → ℝ)
    (hs : ∀ x, (H x).IsSymm)
    (hB : 10 ≤ B) (hα : 2 * (Fintype.card ι + Fintype.card κ) ≤ B)
    (hH : ∀ i j, Fits S 0 (fun x => H x i j))
    (hy : ∀ e, Fits S b (fun x => y x e)) (hb : b+2 ≤ B)
    (n : ℕ) (hn : n+1 ≤ B) : Fits S (B^16) (fun x => W (y x) (den κ (H x) n)) := by
  obtain ⟨w,hw⟩ := ridge_decomp (featureW_ridge n)
  have he (x : Ω) := W_den (H x) (hs x) (y x) n w hw
  simp_rw [he]
  have hd : Fintype.card (PairSpace ι κ) ≤ B := by simpa [PairSpace] using hα
  have hc : (univ : Finset (Feature → Fin (n+1))).card ≤ B^9 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin,
      show Fintype.card Feature = 9 by simp [Feature]]
    exact Nat.pow_le_pow_left hn _
  refine fits_weighted _ _ _ (e := 6) hB hc ?_
  intro z _
  exact fits_mg (fun x => pairCov κ (H x)) (fun x => pairQ (noiseMatrix (y x)) (node z))
    (fun x => pairCov_symm κ _ (hs x)) (fun x => pairQ_symm ..) hB hd
    (fun i j => (fits_pairCov κ H hH i j).mono (by omega))
    (fun i j => (fits_pairQ (fun x => noiseMatrix (y x)) (node z) (fun i j => hy (i,j)) i j).mono
      (by omega)) n (by omega)

end GraphClustering.Cycle.Compute
end
