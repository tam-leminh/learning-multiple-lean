module

public import PressurePaperFar
public import PressurePaperPost
public import PressureOriginalCombine

/-! Retained pairing mean with explicit decay independent of the empirical cutoff. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real
open scoped ENNReal Topology Classical
namespace GraphClustering.Pressure.Paper

open Finset
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.PairCount
open GraphClustering.PairCount.Original (farCenters radius_eventually)
open GraphClustering.PairCount.Paper (localCost localCost_pos farCost)
open GraphClustering.Pressure.Original (Law lowerRate mu lossScale lossScale_eventually)

variable {δ B K L d₀ γ C : ℝ}


private theorem add_fields {A B z E t u : ℝ} {x y : ℝ≥0∞} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : x ≤ ENNReal.ofReal (exp E) * ENNReal.ofReal B)
    (hy : y ≤ ENNReal.ofReal (exp (E+t-u))) :
    ENNReal.ofReal (exp z) * (ENNReal.ofReal A * x + y) ≤
      ENNReal.ofReal (exp (z+E) * (A*B + exp (t-u))) := by
  apply le_trans (mul_le_mul_right (add_le_add (mul_le_mul_right hx _) hy) _)
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_add (by positivity) (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,show E+t-u = E+(t-u) by ring,exp_add E,exp_add z]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Both contributions at fixed first marks obey a common bound. Assigning
one eighth of the angular quartic term to the far sum pays for the number
of centers. The remaining constants are independent of the degree law. -/
theorem field_parts_split (hδ : 0 < δ) (hB : 0 < B) (hK : 0 < K) (hL : 0 < L)
    (hd : 0 < d₀) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ {p l : ℕ} {ρ b b₀ R a S : ℝ}
      {w c : ℕ → ℝ} {f : ℝ → ℝ≥0∞},
      δ ≤ ρ → ρ ≤ 1-δ → 0 < l → (l:ℝ) ≤ L*n → (n:ℝ)/B ≤ p → |b| ≤ B*|R| →
      b₀^2 ≤ b^2 → Law w c a → d₀ ≤ lowerRate w c a (max 1 (artanh (1-δ))) →
      (∀ h : ℝ, f h ≤ ENNReal.ofReal
        (exp (n*S*b₀^2/2 + C*√n*(h^2+b₀^2) - γ*n*(|b₀|-mu w c a |h|)^2))) →
      ENNReal.ofReal (exp (n*S*(b^2-b₀^2)/2)) *
        (ENNReal.ofReal (localCost δ K L 1) * (ENNReal.ofReal (√n) *
          (∫⁻ h in Set.Icc (-1) 1, f h)) +
         ENNReal.ofReal (farCost δ K l) * ∑ h ∈ farCenters ρ (tanh (1/2)) l, f h) ≤
        ENNReal.ofReal (exp (n*S*b^2/2 + lossScale C d₀*(n*b^2)/√n) * (A + exp (p*R^4/8-rate δ B d₀ γ*n))) := by
  have he := far_error_sum hδ hB hK hL hd hγ hC
  have hlc := localCost_pos hδ K L 1
  refine ⟨localCost δ K L 1 * (2 * √(π / ((γ/2)*d₀^2))),by positivity,?_⟩
  filter_upwards [he,lossScale_eventually hγ C d₀,eventually_gt_atTop 0] with n hs hsize hn
  intro p l ρ b b₀ R a S w c f hρ hρ' hl hl' hp hb hb₀ H hrate hf
  have hu : n*b₀^2 ≤ n*b^2 := mul_le_mul_of_nonneg_left hb₀ (Nat.cast_nonneg n)
  have hab : |b₀| ≤ B*|R| := (sq_le_sq.mp hb₀).trans hb
  have hrl := hrate.trans (H.lowerRate_anti zero_le_one (le_max_left _ _))
  have hlocal := H.error_lintegral zero_le_one hd hrl hγ hC hsize hn hu
    (n*S*b₀^2/2) (f := f) (fun h _ => hf h)
  have hfar := hs (f := f) (E := n*S*b₀^2/2 + p*R^4/8) hρ hρ' hl hl' hp hab
    (fun _ hh => H.far_mu hrate hδ hρ hρ' hl hh) hu (fun h _ => (hf h).trans_eq
      (congrArg ENNReal.ofReal (congrArg exp (by ring))))
  rw [show n*S*b₀^2/2 + p*R^4/8 + lossScale C d₀*(n*b^2)/√n =
      n*S*b₀^2/2 + lossScale C d₀*(n*b^2)/√n + p*R^4/8 by ring] at hfar
  refine (add_fields (z := n*S*(b^2-b₀^2)/2) hlc.le (by positivity)
    hlocal hfar).trans_eq ?_
  congr 3
  ring

/-- Retained post-mean bound uniform in the sample dimensions, laws, and angle.
The truncation correction restores the uncut square in the leading exponent. -/
theorem postMean_split (hδ : 0 < δ) (hB : 0 < B) (hK : 0 < K) (hL : 0 < L)
    (hd : 0 < d₀) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ {ℓ p m : ℕ} [NeZero ℓ]
      {P Q : Population ℓ} {ρ D S M δ₀ T τ₀ B₀ ε b b₀ g R a : ℝ}
      {d : Fin n → ℕ} {s : Fin n → Bool} {v : Fin n → ℝ} {w c : ℕ → ℝ},
      PairParams P Q ρ D S δ M → 0 < δ₀ → InBox δ₀ T P.η → Admissible P.η τ₀ B₀ P.triple →
      Good P.η (given P) d v ε → BalancedSigns d s K →
      0 < size d → (size d:ℝ) ≤ L*n → 2*m = size d →
      Cut (given P) (given Q) b b₀ g → ((given Q = given P ∧ n+3*ε ≤ n*S) ∨ b = b₀) →
      (n:ℝ)/B ≤ p → |b| ≤ B*|R| → Law w c a →
      d₀ ≤ lowerRate w c a (max 1 (artanh (1-δ))) →
      (∀ h : ℝ, integrated (given Q) d v ρ b₀ (tanh h) ≤
        exp (n*S*b₀^2/2 + C*√n*(h^2+b₀^2) - γ*n*(|b₀|-mu w c a |h|)^2)) →
      postMean Q d (retained P.η Q d ε K s m P.τ b v) ≤
        ENNReal.ofReal (exp (n*S*b^2/2 + lossScale C d₀*(n*b^2)/√n) * (A + exp (p*R^4/8-rate δ B d₀ γ*n))) := by
  obtain ⟨A,hA,hu⟩ := field_parts_split hδ hB hK hL hd hγ hC
  refine ⟨A,hA,?_⟩
  filter_upwards [hu,radius_eventually zero_lt_one] with n hparts hn
  intro ℓ p m _ P Q ρ D S M δ₀ T τ₀ B₀ ε b b₀ g R a d s v w c
    h hδ₀ hη he hg hs hl hl' hm ht hc hp hb H hrate hf
  refine (postMean_le_field h hδ₀ hη he hg hs hn.1 hl hl' hm ht hc hn.2).trans ?_
  exact hparts (f := fun t => ENNReal.ofReal (integrated (given Q) d v ρ b₀ (tanh t)))
    h.lo h.hi hl hl' hp hb ht.2.1 H hrate (fun t => ENNReal.ofReal_le_ofReal (hf t))

end GraphClustering.Pressure.Paper
end
