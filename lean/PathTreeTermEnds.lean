module

public import PathEndpointPath
public import PathMainTermTrace
public import LocalLimits

/-! Endpoint tests on a centred path. Keep the actual two-degree law for
each sign assignment and flag pattern, then split off its Poisson limit. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree
open Endpoint

variable {ℓ n j : ℕ} {η : Param ℓ} {δ R τ H B : ℝ} {e f : Candidate}

def ends (e f : Candidate) (a c : ℕ) : ℝ :=
  (e.h a * f.h a) * (e.h c * f.h c)

def actual (η : Param ℓ) (e f : Candidate) (n : ℕ) (τ : ℝ)
    (x : Fin (j+2) → Fin ℓ) (z : Fin (j+2) → Bool) (b : ↥(line (j+1)) → Bool) : ℝ :=
  givenFlags n η τ (line (j+1)) b (fun i => (x i, z i)) 0 (Fin.last (j+1)) (ends e f)

def poisson (η : Param ℓ) (e f : Candidate)
    (x : Fin (j+2) → Fin ℓ) (b : ↥(line (j+1)) → Bool) : ℝ :=
  poissonEnds η (Nat.succ_pos j) b (fun i => (x i, false)) (ends e f)

theorem ends_bound (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (a c : ℕ) : |ends e f a c| ≤ H^4 := by
  have h (k : ℕ) : |e.h k * f.h k| ≤ H^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (he.h_le k) (hf.h_le k) (abs_nonneg _) ((abs_nonneg _).trans (he.h_le 0))
  rw [ends, abs_mul, show H^4 = H^2 * H^2 by ring]
  exact mul_le_mul (h a) (h c) (abs_nonneg _) (sq_nonneg _)

theorem poisson_bound (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (x : Fin (j+2) → Fin ℓ) (b : ↥(line (j+1)) → Bool) :
    |poisson η e f x b| ≤ H^4 := by
  unfold poisson poissonEnds
  apply P_bound (hδ.le.trans (hη.rate _))
  intro a
  apply P_bound (hδ.le.trans (hη.rate _))
  intro c
  exact ends_bound he hf _ _

theorem poisson_full (η : Param ℓ) (e f : Candidate) (x : Fin (j+2) → Fin ℓ) :
    poisson η e f x (fun _ => true) = poissonFactor η e f j x := by
  simp only [poisson, poissonEnds, leftCount, rightCount, Endpoint.bit, ite_true, ends,
    Nat.one_add, poissonFactor, endpointPoisson]
  rw [← tsum_mul_right]
  refine tsum_congr fun a => ?_
  simp only [← tsum_mul_left]
  exact tsum_congr fun c => by ring

def endCost (δ R H : ℝ) : ℝ :=
  H^4 * (16 * (cap δ R)^2 + 8 * cap δ R)

theorem cap_pos [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) : 0 < cap δ R :=
  (hδ.trans_le (hη.rate 0)).trans_le ((hη.rate_le _).trans (le_max_right _ _))

theorem actual_error [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (ht : |τ| ≤ 1) (hn : cap δ R ≤ n) (hj : j+2 ≤ n)
    (x : Fin (j+2) → Fin ℓ) (z : Fin (j+2) → Bool) (b : ↥(line (j+1)) → Bool) :
    |actual η e f n τ x z b - poisson η e f x b| ≤
      endCost δ R H * ((j:ℝ)+2) / n := by
  have h := path_given_error hδ hη ht hn (Nat.succ_pos j) hj b
    (fun i => (x i,z i)) (ends_bound he hf)
  refine h.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  unfold endCost chordCoeff errorCoeff
  push_cast
  rw [mul_assoc (H^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [mul_nonneg (sq_nonneg (cap δ R)) (Nat.cast_nonneg (α := ℝ) j),
    sq_nonneg (cap δ R)]

theorem residual_ends (η : Param ℓ) (e f : Candidate) (n : ℕ) (τ : ℝ)
    (x : Fin (j+2) → Fin ℓ) (z : Fin (j+2) → Bool)
    (b b' : ↥(line (j+1)) → Bool)
    (hl : leftCount (Nat.succ_pos j) b = leftCount (Nat.succ_pos j) b')
    (hr : rightCount (Nat.succ_pos j) b = rightCount (Nat.succ_pos j) b') :
    actual η e f n τ x z b - poisson η e f x b =
      actual η e f n τ x z b' - poisson η e f x b' := by
  rw [actual, actual, interior_irrelevant n η τ (Nat.succ_pos j) b b' _ _ hl hr]
  simp only [poisson, poissonEnds, hl, hr]

end GraphClustering.Path.Tree
end

