module

public import CycleComputeTables

/-! Lemma 31. Each ordered mixed derivative uses at most four more interpolation variables, regardless of the number of rows and columns. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {Ω : Type} {S : Set (Ω → ℝ)} {B : ℕ}
variable {σ : Type} [Fintype σ]
variable [DecidableEq σ]


omit [DecidableEq σ] [Fintype σ] in
theorem multi_pd {j : ℕ} (b : Fin j → σ) (i : σ) (P : Poly σ) :
    multi b (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (multi b P) := by
  induction j generalizing P with
  | zero => simp
  | succ j ih =>
    rw [multi_succ, MvPolynomial.pderiv_comm, ih, multi_succ]

theorem fits_multi (P : Ω → Poly σ) {n : ℕ}
    (hP : ∀ x, (P x).totalDegree ≤ n) (hB : 10 ≤ B) (hn : n+1 ≤ B)
    (he : ∀ (y : Ω → σ → ℝ) (c : ℕ), (∀ i, Fits S c (fun x => y x i)) → c+2 ≤ B →
      Fits S (B^16) (fun x => W (y x) (P x)))
    {j c : ℕ} (a : Fin j → σ) (y : Ω → σ → ℝ)
    (hy : ∀ i, Fits S c (fun x => y x i)) (hc : c+j+2 ≤ B) :
    Fits S (B^(16+2*j)) (fun x => W (y x) (multi a (P x))) := by
  induction j generalizing c y with
  | zero =>
    simp only [multi_zero]
    exact he _ c hy (by omega)
  | succ j ih =>
    have hh (x : Ω) : W (y x) (multi a (P x)) = ∑ z : Fin (n+1),
        ((1:ℕ).factorial * weights n 1 z) * W (bump (y x) (a 0) z.val) (multi (Fin.tail a) (P x)) := by
      rw [multi_succ, multi_pd]
      exact W_pd 1 (y x) (a 0) _ ((multi_deg ..).trans (hP x))
    simp_rw [hh]
    rw [show 16 + 2*(j+1) = 16 + 2*j + 2 by omega]
    refine fits_weighted_one _ _ _ (e := 16+2*j) hB (by simpa using hn) ?_
    intro z _
    exact ih (Fin.tail a) (c := c+1) (fun x => bump (y x) (a 0) z.val)
      (fun i => (hy i).add (Fits.const S _)) (by omega)

theorem fits_sum {α : Type} (s : Finset α) (F : α → Ω → ℝ)
    {e d : ℕ} (hB : 10 ≤ B) (hc : s.card ≤ B^d) (h : ∀ i ∈ s, Fits S (B^e) (F i)) :
    Fits S (B^(e+1+d)) (fun x => ∑ i ∈ s, F i x) :=
  (fits_weighted s (fun _ => 1) F hB hc h).congr fun _ => by simp

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem fits_cross (H : Ω → Matrix ι ι ℝ) (y : Ω → ι × κ → ℝ)
    (hs : ∀ x, (H x).IsSymm)
    (hB : 10 ≤ B) (hα : 2 * (Fintype.card ι + Fintype.card κ) ≤ B)
    (hH : ∀ i j, Fits S 0 (fun x => H x i j))
    (hy : ∀ e, Fits S 0 (fun x => y x e))
    (n m : ℕ) (hn : n+1 ≤ B) (hm : m+1 ≤ B) (j : ℕ) (hj : j ≤ 4) :
    Fits S (B^35) (fun x => contraction (y x) (num κ (H x) n) j (den κ (H x) m)) := by
  have hc : (univ : Finset (Fin j → ι × κ)).card ≤ B^8 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hd : Fintype.card ι * Fintype.card κ ≤ B^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact (Nat.pow_le_pow_left hd j).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega))
  have hd : B^(16+2*j) ≤ B^24 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [contraction_apply]
  refine Fits.scale_cost (e := 34) ?_ hB _
  refine fits_sum _ _ (e := 25) hB hc ?_
  intro a _
  refine Fits.product_cost (e := 24) ?_ ?_ hB
  · exact (fits_multi (fun x => num κ (H x) n) (fun _ => num_deg ..) hB hn
      (fun z _ hz hb => fits_W_num H z hB hα hH hz hb n hn)
      a y hy (by omega)).mono hd
  · exact (fits_multi (fun x => den κ (H x) m) (fun _ => den_deg ..) hB hm
      (fun z _ hz hb => fits_W_den H z hs hB hα hH hz hb m hm)
      a y hy (by omega)).mono hd

theorem fits_W_trace (H : Ω → Matrix ι ι ℝ) (y : Ω → ι × κ → ℝ)
    (hs : ∀ x, (H x).IsSymm)
    (hB : 10 ≤ B) (hα : 2 * (Fintype.card ι + Fintype.card κ) ≤ B)
    (hH : ∀ i j, Fits S 0 (fun x => H x i j))
    (hy : ∀ e, Fits S 0 (fun x => y x e))
    (k : ℕ) (hk : 0 < k) (hkB : 2*k+1 ≤ B) :
    Fits S (B^40) (fun x => W (y x) (tracePolynomial κ (H x) k)) := by
  have he (x : Ω) := W_trace _ (hs x) (y x) k hk
  simp_rw [he]
  refine Fits.scale_cost (e := 39) ?_ hB _
  refine fits_weighted_one _ _ _ (e := 37) hB (by simpa using hkB) ?_
  intro j hj
  refine fits_sum _ _ (e := 35) (d := 1) hB (by simp; omega) ?_
  intro l hl
  rw [mem_range] at hj hl
  exact fits_cross H y hs hB hα hH hy _ _ (by omega) (by omega) _ (by omega)

theorem fits_cycle (H : Ω → Matrix ι ι ℝ) (Y : Ω → Matrix ι κ ℝ)
    (hs : ∀ x, (H x).IsSymm)
    (hB : 10 ≤ B) (hα : 2 * (Fintype.card ι + Fintype.card κ) ≤ B)
    (hH : ∀ i j, Fits S 0 (fun x => H x i j))
    (hY : ∀ i j, Fits S 0 (fun x => Y x i j))
    (hN : Fits S 0 (fun _ => cycleScale ι κ))
    (k : ℕ) (hk : 0 < k) (hkB : 2*k+1 ≤ B) :
    Fits S (B^41) (fun x => cycle k (H x) (Y x)) := by
  by_cases hz : cycleScale ι κ = 0
  · exact ((Fits.const S 0).mono (Nat.zero_le _)).congr fun _ => by
      rw [cycle, hz, zero_pow hk.ne', div_zero]
  have hw := fits_W_trace H (fun x e => Y x e.1 e.2) hs hB hα hH (fun e => hY _ _) k hk hkB
  have hh := (hN.pow k).mono (b := B^40)
    ((show k * (0+1) ≤ B by omega).trans (Nat.le_self_pow (by decide) B))
  exact ((hw.div hh (fun _ => pow_ne_zero _ hz)).mono (add_cost hB 40)).congr fun _ => by
    rw [cycle, W_eq]

end GraphClustering.Cycle.Compute
end
