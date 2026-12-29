module

public import PathEndpointTensor

/-! Appendix N, Step 5 of Lean Lemma 18. At two distinct vertices of an
arbitrary finite core, the exterior degree counts may be replaced by
independent Poisson variables for any bounded test. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {ℓ n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {η : Param ℓ} {δ R τ B : ℝ} {F : ℕ → ℕ → ℝ}

/-- The count law in LocalBase is the push-forward of the finite product
of outside stars. This identity holds before any approximation. -/
theorem starProb_hasSum (n : ℕ) (η : Param ℓ) (τ : ℝ) (x : V → Label ℓ) (i j : V)
    (F : ℕ → ℕ → ℝ) :
    HasSum (fun d => starProb n η τ x d * F (d i) (d j))
      (draws (starMass n η τ x) (fun u => bit (u i)) (fun u => bit (u j))
        (n - Fintype.card V) F) := by
  let A := Fin (n - Fintype.card V) → V → Bool
  let c (u : A) (v : V) := ∑ a, bit (u a v)
  let w (u : A) := ∏ a, starMass n η τ x (u a)
  have h := hasSum_sum (s := univ) fun u : A => fun _ =>
    (hasSum_ite_eq' (c u) (F (c u i) (c u j))).mul_left (w u)
  refine h.congr_fun ?_
  intro d
  rw [starProb, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  have hiff : (∀ v, (∑ a, if u a v then (1:ℕ) else 0) = d v) ↔ c u = d :=
    funext_iff.symm
  simp only [hiff]
  by_cases hd : c u = d
  · subst d
    simp [w]
  · simp [hd]

def errorCoeff (δ R : ℝ) (m : ℕ) : ℝ :=
  16 * (cap δ R)^2 + 4 * m * cap δ R

theorem draws_pair [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : cap δ R ≤ n) (hcard : Fintype.card V ≤ n) (x : V → Label ℓ)
    {i j : V} (hij : i ≠ j) (hF : ∀ i j, |F i j| ≤ B) :
    |draws (starMass n η τ x) (fun u => bit (u i)) (fun u => bit (u j))
      (n - Fintype.card V) F - pair (η.2 (x i).1) (η.2 (x j).1) F| ≤
      B * errorCoeff δ R (Fintype.card V) / n := by
  have hp (a : V) := div_nonneg (hδ.le.trans (hη.rate (x a).1))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hu (a : V) : η.2 (x a).1 / n ≤ cap δ R / n :=
    div_le_div_of_nonneg_right ((hη.rate_le _).trans (le_max_right _ _)) (Nat.cast_nonneg _)
  have hn' : 0 < (n : ℝ) :=
    (hδ.trans_le (hη.rate (x i).1)).trans_le
      ((hη.rate_le _).trans ((le_max_right _ _).trans hn))
  have h := tensorize (starMass n η τ x) (fun u => bit (u i)) (fun u => bit (u j))
    (starMass_nonneg hδ hη ht hn x) (starMass_sum hη n τ x) (hp i) (hp j)
    (fun G hG => one_step hδ hη ht hn x hij hG)
    (fun G hG => pair_dummy (hp i) (hp j) (hu i) (hu j)
      ((hu i).trans (div_le_one_of_le₀ hn hn'.le)) hG)
    (n - Fintype.card V) (Fintype.card V) hF
  rw [Nat.sub_add_cancel hcard, mul_div_cancel₀ _ hn'.ne', mul_div_cancel₀ _ hn'.ne',
    Nat.cast_sub hcard] at h
  refine h.trans_eq ?_
  unfold errorCoeff
  field_simp
  ring

/-- Uniform bound for all endpoint labels, all bounded tests and all
finite cores. On a path of length j, take card V = j+1. This includes
the single-edge case when the endpoints share their internal indicator. -/
theorem starProb_pair [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : cap δ R ≤ n) (hcard : Fintype.card V ≤ n) (x : V → Label ℓ)
    {i j : V} (hij : i ≠ j) (hF : ∀ i j, |F i j| ≤ B) :
    |(∑' d, starProb n η τ x d * F (d i) (d j)) -
      ∑' a, phi (η.2 (x i).1) a * ∑' b, phi (η.2 (x j).1) b * F a b| ≤
      B * errorCoeff δ R (Fintype.card V) / n := by
  rw [(starProb_hasSum n η τ x i j F).tsum_eq]
  exact draws_pair hδ hη ht hn hcard x hij hF

end GraphClustering.Path.Endpoint
end

