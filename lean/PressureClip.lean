module

public import PressurePair

/-! Truncation for equal laws, both signs of the angle and arbitrary aspect ratio. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.Degree GraphClustering.PairTest
open scoped ENNReal
variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {P : Population ℓ}
variable {d : Fin n → ℕ} {v : Fin n → ℝ}
variable {m : ℕ} {s : Fin n → Bool} {j : Fin n → Label ℓ}
variable {τ σ K L ε γ M : ℝ}
variable {Q : Population ℓ} {b₀ S : ℝ}


def root (t : Fin n → ℝ) (i : Fin n) := √(t i)

def Cut (μ ν : ℕ → Measure ℝ) (b b₀ γ : ℝ) :=
  LoadingPair μ ν |b₀| γ ∧ b₀^2 ≤ b^2 ∧ |b-b₀| ≤ (b^2-b₀^2)/2

theorem cut_exists {μ ν : ℕ → Measure ℝ} (h : ν = μ ∨ ∀ k, 2/3 ≤ second (ν k))
    (b : ℝ) : ∃ b₀ γ, Cut μ ν b b₀ γ ∧ (ν = μ ∨ b = b₀) := by
  rcases h with h | h
  · let t := max (-1) (min 1 b)
    have ht : |t| ≤ 1 := abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
    have hu : |b-t| ≤ (b^2-t^2)/2 := by
      unfold t
      rcases le_total b 1 with hb | hb
      · rw [min_eq_right hb]
        rcases le_total b (-1) with h₁ | h₁
        · rw [max_eq_left h₁,abs_of_nonpos (by linarith)]
          nlinarith [sq_nonneg (b+1)]
        · rw [max_eq_right h₁]; simp
      · rw [min_eq_left hb,max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_nonneg
          (sub_nonneg.mpr hb)]
        nlinarith [sq_nonneg (b-1)]
    exact ⟨t,_,⟨Or.inl ⟨h,ht,rfl⟩,by linarith [abs_nonneg (b-t)],hu⟩,Or.inl h⟩
  · exact ⟨b,0,⟨Or.inr ⟨h,rfl⟩,le_rfl,by simp⟩,Or.inr rfl⟩

theorem truncate_sum {μ ν : ℕ → Measure ℝ} (h : Cut μ ν b b₀ γ)
    {t : Fin n → ℝ} (s : Fin n → Bool) (j : Fin n → Label ℓ)
    (hv : ∑ i, v i^2 ≤ n*S) (ht : ∑ i, root t i^2 ≤ n*S) :
    interactionSum v b s j t ≤ interactionSum v b₀ s j t +
      n*S*(b^2-b₀^2)/2 := by
  have hu (i : Fin n) :
      b*v i*√(t i)*spin (s i,(j i).2) - b₀*v i*√(t i)*spin (s i,(j i).2) ≤
        (b^2-b₀^2)/4*(v i^2 + root t i^2) := by
    rw [← sub_mul,← sub_mul,← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_spin,mul_one,abs_mul,abs_mul]
    have h₁ : |v i| * |√(t i)| ≤ (v i^2 + root t i^2)/2 := by
      unfold root
      nlinarith [sq_abs (v i),sq_abs (√(t i)),sq_nonneg (|v i| - |√(t i)|)]
    rw [mul_assoc]
    exact (mul_le_mul h.2.2 h₁ (by positivity) ((abs_nonneg _).trans h.2.2)).trans_eq (by ring)
  have hh := sum_le_sum (s := univ) fun i _ => hu i
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib] at hh
  have he := mul_le_mul_of_nonneg_left (add_le_add hv ht)
    (div_nonneg (sub_nonneg.mpr h.2.1) (by norm_num : (0:ℝ) ≤ 4))
  unfold interactionSum
  linarith only [hh,he]

theorem truncation [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R P.η)
    {τ₀ B : ℝ} (he : Admissible P.η τ₀ B P.triple)
    (h : Cut (given P) (given Q) b b₀ γ) (h' : (given Q = given P ∧
      n+3*ε ≤ n*S) ∨ b = b₀) {t : Fin n → ℝ} (s : Fin n → Bool)
    (j : Fin n → Label ℓ) (hv : Good P.η (given P) d v ε)
    (ht : Good P.η (given Q) d (root t) ε) :
    interactionSum v b s j t ≤ interactionSum v b₀ s j t + n*S*(b^2-b₀^2)/2 := by
  rcases h' with ⟨hh,hsize⟩ | h₀
  · rw [hh] at ht
    have hp := given_laws hδ hη
    exact truncate_sum h s j ((hv.square hp hδ hη he).trans hsize)
      ((ht.square hp hδ hη he).trans hsize)
  · rw [h₀]; simp

end GraphClustering.Pressure
end
