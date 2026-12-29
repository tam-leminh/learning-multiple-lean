module

public import PathWalkFitProfile
public import PathMainTermCoordinates

/-! The cutoff, candidate family and strength calibration in Appendix N. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open MeasureTheory Filter Real Degree LocalLaw
open scoped Classical Topology

variable {ℓ n : ℕ} {δ R B B₀ B₁ B₂ t G d : ℝ} {η θ : Param ℓ}

theorem cutoff_exists (n : ℕ) (h₀ : 0 < B₂) (h₁ : B₂ < 1) :
    ∃ L : ℕ, 1 ≤ L ∧ (n : ℝ) * B₂^(3*L) ≤ 1 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).const_mul (n : ℝ)
  rw [mul_zero] at h
  obtain ⟨L, hL, hn⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (h.eventually (ge_mem_nhds zero_lt_one))).exists
  exact ⟨L, hL, (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h₀.le h₁.le (by omega : L ≤ 3 * L)) (Nat.cast_nonneg n)).trans hn⟩

/-- The least positive length with n B₂^(3L) ≤ 1. -/
def walkCutoff (n : ℕ) (B₂ : ℝ) : ℕ :=
  if h : 0 < B₂ ∧ B₂ < 1 then Nat.find (cutoff_exists n h.1 h.2) else 1

theorem walkCutoff_spec (n : ℕ) (h₀ : 0 < B₂) (h₁ : B₂ < 1) :
    let L := walkCutoff n B₂
    1 ≤ L ∧ (n:ℝ) * B₂^(3*L) ≤ 1 ∧ (1 < L → 1 < (n:ℝ) * B₂^(3*(L-1))) := by
  simp only [walkCutoff, dite_eq_left (And.intro h₀ h₁)]
  have h := cutoff_exists n h₀ h₁
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro hl
  exact lt_of_not_ge (fun hle => Nat.find_min h
    (by omega : Nat.find h - 1 < Nat.find h) ⟨by omega, hle⟩)

/-- These are the candidates in Lemma 18. The norm is at the fitted law
and the branching constraint uses the smaller of the two parameters. -/
def Eligible (η θ : Param ℓ) (B₁ G d : ℝ) (e : Candidate) : Prop :=
  Bounded 1 G e ∧ 2*d ≤ ‖vector θ e‖ ∧ min (cg η) (cg θ) * e.t^2 ≤ B₁

def vertexOnly (G : ℝ) : Candidate := ⟨fun _ => G, fun _ => 0, 0⟩

/-- A fixed index type works even for an empty candidate set. -/
def walkFamily (η θ : Param ℓ) (B₁ G d : ℝ) (e : Candidate) : Candidate :=
  if Eligible η θ B₁ G d e then e else vertexOnly G

theorem walkFamily_eq {e : Candidate} (he : Eligible η θ B₁ G d e) :
    walkFamily η θ B₁ G d e = e := by simp [walkFamily, he]

variable [NeZero ℓ]

private theorem vertexOnly_norm (hδ : 0 < δ) (hθ : InBox δ R θ) (hG : 0 ≤ G) :
    ‖vector θ (vertexOnly G)‖ = G := by
  have hc : MainControlled θ G 0 (vertexOnly G) := by
    constructor <;> simp [vertexOnly, hG, abs_of_nonneg hG]
  have h := vector_inner_expansion hδ hθ (by norm_num : (0:ℝ) < 1) hc hc
  rw [real_inner_self_eq_norm_sq] at h
  simp only [vertexOnly, diagonalTerm, pathTerm, mul_zero, zero_mul, zero_pow
    (Nat.succ_ne_zero _), tsum_zero, add_zero, tsum_mul_right, (mass_hasSum hθ).tsum_eq,
    one_mul] at h
  rw [← sq] at h
  exact (sqrt_sq (norm_nonneg _)).symm.trans ((congrArg Real.sqrt h).trans (sqrt_sq hG))

theorem walkFamily_bounds (hδ : 0 < δ) (hθ : InBox δ R θ) (hG : 0 < G)
    (hnear : B₁ + |cg η - cg θ| ≤ B₂) (d : ℝ) (i : Candidate) :
    2 * min d (G / 2) ≤ ‖vector θ (walkFamily η θ B₁ G d i)‖ ∧
    Bounded (min 1 (√(B₂ / cg θ))) G (walkFamily η θ B₁ G d i) := by
  unfold walkFamily
  split
  · rename_i hi
    refine ⟨(mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
        hi.2.1, bounded_of_subcritical (cg_pos hδ hθ) hi.1.g hi.1.h hi.1.t ?_⟩
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans
      (cutoff_transfer hi.1.t hi.2.2 hnear)
  · rw [vertexOnly_norm hδ hθ hG.le]
    refine ⟨by linarith only [min_le_right d (G / 2)], ?_⟩
    constructor <;> simp [vertexOnly, abs_of_pos hG, hG.le]

theorem generating_calibration (P : Population ℓ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (ht : t < 1) (hτ : |P.τ| ≤ t) (hB : B < 1) (hp : P.B ≤ B)
    {Λ : ℝ} (hΛ : P.ν ^ 2 * P.Phi ≤ Λ) :
    let S := vector P.η (fromTriple P.η P.triple)
    0 < ‖S‖ ∧ ‖S‖ ≤ √(16 + R * 16 / (1-B)) ∧ P.ν ≤ √Λ / exp (-R) ∧
      P.ν * ‖S‖ = √(P.ν^2 * P.Phi) := by
  have he : Admissible P.η t B P.triple :=
    P.moments.admissible hδ hη hτ (P.graph_level.trans_le hp)
  have hn : ‖vector P.η (fromTriple P.η P.triple)‖ = rawNorm P.η P.triple := by
    rw [vector_triple hδ hη hB he, lift_norm]
    rfl
  have hcal : P.ν * rawNorm P.η P.triple = √(P.ν^2 * P.Phi) := by
    rw [rawNorm_eq hδ hη hB he, P.raw_product, sqrt_mul (sq_nonneg _), sqrt_sq P.strength.le]
  simp only [hn]
  exact ⟨rawNorm_pos hδ hη ht hB he, rawNorm_le hδ hη ht hB he,
    (le_div_iff₀ (exp_pos _)).mpr ((mul_le_mul_of_nonneg_left
      (rawNorm_lower hδ hη ht hB he) P.strength.le).trans (hcal.trans_le (sqrt_le_sqrt hΛ))),
    hcal⟩

end GraphClustering.Path.Basis
end
