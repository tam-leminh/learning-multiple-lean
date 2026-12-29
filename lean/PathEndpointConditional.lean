module

public import PathEndpointChords

/-! Two endpoints conditional on the prescribed core labels and edge
flags. The remaining internal edges need not be conditioned absent. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {n ℓ : ℕ} {V : Type} [Fintype V] [LinearOrder V] {E : Finset (V × V)}

variable {η : Param ℓ} {δ R τ B : ℝ} {T : ℕ → ℕ → ℝ}

theorem givenFlags_one (hη : InBox δ R η) (n : ℕ) (τ : ℝ)
    (E : Finset (V × V)) (b : ↥E → Bool) (x : V → Label ℓ) (i j : V) :
    givenFlags n η τ E b x i j (fun _ _ => 1) = 1 := by
  simp only [givenFlags,draws,padded,mul_one,
    product_total (w := fun _ : Out n V => starMass n η τ x) (fun _ => starMass_sum hη n τ x),
    extra_total]

theorem pinned_ratio (hη : InBox δ R η) (hE : Simple E) (τ : ℝ)
    (b : ↥E → Bool) (x : V → Label ℓ) (f : V ↪ Fin n) (i j : V)
    (hp : 0 < pinned η τ E b x f i j (fun _ _ => 1)) (T : ℕ → ℕ → ℝ) :
    pinned η τ E b x f i j T / pinned η τ E b x f i j (fun _ _ => 1) =
      givenFlags n η τ E b x i j T := by
  rw [pinned_eq η τ hE, givenFlags_one hη, mul_one] at hp
  rw [pinned_eq η τ hE, pinned_eq η τ hE, givenFlags_one hη, mul_one,
    mul_div_cancel_left₀ _ hp.ne']

def chordCoeff (δ R : ℝ) (m : ℕ) := errorCoeff δ R m + 4 * m * cap δ R

theorem endpoint_error [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : cap δ R ≤ n) (hcard : Fintype.card V ≤ n) (E : Finset (V × V)) (b : ↥E → Bool)
    (x : V → Label ℓ) {i j : V} (hij : i ≠ j) (hT : ∀ a c, |T a c| ≤ B) :
    |givenFlags n η τ E b x i j T -
      pair (η.2 (x i).1) (η.2 (x j).1) (shift T (internal E b i) (internal E b j))| ≤
      B * chordCoeff δ R (Fintype.card V) / n := by
  let F := shift T (internal E b i) (internal E b j)
  let p := η.2 (x i).1
  let q := η.2 (x j).1
  let w := extraWeight n η τ E x
  let D (t : ↥(missing E) → Bool) := draws (starMass n η τ x) (fun v => bit (v i))
    (fun v => bit (v j)) (n - Fintype.card V) (padded E b i j T t)
  let c := B * errorCoeff δ R (Fintype.card V) / n
  have hB := (abs_nonneg _).trans (hT 0 0)
  have hp : 0 ≤ p := hδ.le.trans (hη.rate _)
  have hq : 0 ≤ q := hδ.le.trans (hη.rate _)
  have hD (t : ↥(missing E) → Bool) : |D t - pair p q F| ≤
      c + 2 * B * ((extraDegree E t i:ℝ) + extraDegree E t j) := by
    have hG : ∀ a c, |padded E b i j T t a c| ≤ B := fun _ _ => hT _ _
    apply (abs_sub_le _ _ _).trans
    refine add_le_add (draws_pair hδ hη ht hn hcard x hij hG) ?_
    by_cases he : extraDegree E t i = 0 ∧ extraDegree E t j = 0
    · have hd : padded E b i j T t = F := by
        funext a c
        simp [padded,F,shift,he.1,he.2]
      simp [hd, p, q, he.1, he.2]
    have hu : (1:ℝ) ≤ (extraDegree E t i:ℝ) + extraDegree E t j := by
      exact_mod_cast (show 1 ≤ extraDegree E t i + extraDegree E t j by omega)
    refine (abs_sub _ _).trans ?_
    exact (add_le_add (pair_bound hp hq hG) (pair_bound hp hq
      (show ∀ a c, |F a c| ≤ B from fun _ _ => hT _ _))).trans
      (by rw [← two_mul]; exact le_mul_of_one_le_right (by positivity) hu)
  have hw : ∑ t, w t = 1 := extra_total _ _ _ _ _
  change |(∑ t, w t * D t) - pair p q F| ≤ _
  rw [show pair p q F = ∑ t, w t * pair p q F by rw [← sum_mul,hw,one_mul],
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ t, w t * (c + 2 * B * ((extraDegree E t i:ℝ) + extraDegree E t j)) := by
      refine sum_le_sum fun t _ => ?_
      have ht' : 0 ≤ w t := extra_nn hδ hη ht hn x E t
      rw [← mul_sub,abs_mul,abs_of_nonneg ht']
      exact mul_le_mul_of_nonneg_left (hD t) ht'
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hw, one_mul,
        mul_left_comm (w _) (2*B), ← mul_sum]
      apply (add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left (extra_bound hδ hη ht n x E i) (by positivity : 0 ≤ 2*B))
        (mul_le_mul_of_nonneg_left (extra_bound hδ hη ht n x E j) (by positivity : 0 ≤ 2*B)))).trans_eq
      unfold c chordCoeff
      ring

end GraphClustering.Path.Endpoint
end

