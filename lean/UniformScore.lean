module

public import UniformFactorial
public import UniformCycleFeatures
public import CycleComputeCross

/-! Uniform generator of the numerator and denominator in the corrected trace. -/

@[expose] public section
namespace GraphClustering.Uniform.Score
open GraphClustering.Cycle GraphClustering.Cycle.Compute

inductive Slot (ι κ : Type)
  | scale
  | num (t : ι × κ → ℕ) (n : ℕ) (z w : Fin (n+1))
  | den (t : ι × κ → ℕ) (n : ℕ) (z : Feature → Fin (n+1))
  | feature (n : ℕ) (z : Feature → Fin (n+1))

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def valid (B : ℕ) : Slot ι κ → Prop
  | .scale => True
  | .num t n _ _ | .den t n _ => (∀ i, t i ≤ 4*B) ∧ n+1 ≤ B
  | .feature n _ => n+1 ≤ B

noncomputable def read (H : Matrix ι ι ℝ) (y : ι × κ → ℝ) : Slot ι κ → ℝ
  | .scale => cycleScale ι κ
  | .num t n z w => PowerSeries.coeff n
      (numerator (shifted H (fun i => y i + t i) z.val w.val))
  | .den t n z => mg (pairCov κ H)
      (pairQ (noiseMatrix (fun i => y i + t i)) (node z)) n
  | .feature n z => featureWeights n z

def numExpr (n : ℕ) (t : ι × κ → ℕ) : Expr (Slot ι κ) :=
  .sum fun j : Fin (n+1) => .mul (.div .one (factorial j.val))
    (.sum fun z : Fin (n+1) => .mul (.mul (factorial j.val) (.weight n j.val z))
      (.sum fun w : Fin (n+1) => .mul (.mul (factorial j.val) (.weight n j.val w))
        (.var (.num t n z w))))

def denExpr (n : ℕ) (t : ι × κ → ℕ) : Expr (Slot ι κ) :=
  .sum fun z : Feature → Fin (n+1) =>
    .mul (.mul (.var (.feature n z)) (factorial n)) (.var (.den t n z))

variable {B : ℕ} (H : Matrix ι ι ℝ) (y : ι × κ → ℝ)

theorem den_cert (hs : H.IsSymm) (hB : 10 ≤ B) (n : ℕ) (hn : n+1 ≤ B)
    (t : ι × κ → ℕ) (ht : ∀ i, t i ≤ 4*B) :
    Cert (read H y) (valid B) B 30 (denExpr n t)
      (W (fun i => y i + t i) (den κ H n)) := by
  rw [denExpr,W_den_table H hs]
  have hc : Fintype.card (Feature → Fin (n+1)) ≤ B^9 := by
    rw [Fintype.card_fun, Fintype.card_fin,
      show Fintype.card Feature = 9 by simp [Feature]]
    exact Nat.pow_le_pow_left hn _
  refine Cert.mono (Cert.sum (e := 6) ?_ hB hc) hB (by decide)
  intro z
  have hf := Cert.var (x := read H y) (P := valid B) (B := B) (i := .feature n z)
    (by exact hn)
  have hg := Cert.var (x := read H y) (P := valid B) (B := B) (i := .den t n z)
    (by exact ⟨ht,hn⟩)
  exact ((hf.mono hB (show 0 ≤ 4 by decide)).mul (factorial_cert hB hn) hB).mul
    (hg.mono hB (by decide)) hB

theorem num_cert (hB : 10 ≤ B) (n : ℕ) (hn : n+1 ≤ B)
    (t : ι × κ → ℕ) (ht : ∀ i, t i ≤ 4*B) :
    Cert (read H y) (valid B) B 30 (numExpr n t)
      (W (fun i => y i + t i) (num κ H n)) := by
  rw [numExpr,W_num,← Fin.sum_univ_eq_sum_range]
  have hc : Fintype.card (Fin (n+1)) ≤ B^1 := by simpa using hn
  refine Cert.mono (Cert.sum (e := 18) ?_ hB hc) hB (by decide)
  intro j
  have hj := factorial_cert (x := read H y) (P := valid B) hB (show j.val+1 ≤ B by omega)
  have hw (z : Fin (n+1)) := (hj.mono hB (show 4 ≤ 10 by decide)).mul
    (Cert.weight (m := j.val) (z := z) hB hn) hB
  refine Cert.mul (e := 17) ?_ (Cert.sum (e := 15) ?_ hB hc) hB
  · rw [← one_div]
    exact ((Cert.one.mono hB (by decide)).div hj hB (by positivity)).mono hB (by decide)
  intro z
  refine Cert.mul (e := 14) ((hw z).mono hB (by decide)) (Cert.sum (e := 12) ?_ hB hc) hB
  intro w
  have hf := Cert.var (x := read H y) (P := valid B) (B := B) (i := .num t n z w)
    (by exact ⟨ht,hn⟩)
  exact (hw w).mul (hf.mono hB (by decide)) hB

end GraphClustering.Uniform.Score
