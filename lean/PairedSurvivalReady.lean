module

public import PairedSurvivalRates

/-! A uniform translated-score estimate for all early separation scales
on a given clock. No assumption on the behavior of the matrices across
replicates is needed. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.Replicate.Paired

open Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
  GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical ProbabilityTheory

variable {m n p J j M : ℕ} {A : Bool → Fin m → Op n} {x : Bool → Fin m → Spike n p}
  {B C d a b L K T : ℝ}


def price (m j : ℕ) (K T b a : ℝ) : ℝ :=
  K/T * exp (cutoff b a j - cycleTime m j/2) + K * exp (-T^(1/4:ℝ)/4)

def Ready (m n : ℕ) (B C d L T K : ℝ) :=
  ∀ {p j : ℕ} {b a : ℝ} {A : Bool → Fin m → Op n} {x : Bool → Fin m → Spike n p},
    Side n p B → 0 ≤ b → 0 ≤ a → (j:ℝ) ≤ T^(1/8:ℝ) →
    (∀ u r, Regular B (A u r) (x u r)) →
    (∀ u r, |(x u r).rate (A u r)| ≤ 1 + C*log n*(n:ℝ)^(-1/3:ℝ)) →
    Separated A j d → MeanLower A x j (boundaryHorizon T) L →
    standard m n p (passes A x (boundaryHorizon T) b a) ≤
      ENNReal.ofReal (price m j K T b a)

theorem ready {T : ℕ → ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hC : B^2 ≤ C)
    (hd : 0 < d) (L : ℝ) (ht : Tendsto T atTop atTop)
    (ht' : ∀ᶠ n in atTop, T n ≤ log n / 6) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, Ready m n B C d L (T n) K := by
  obtain ⟨R,hR,hg⟩ := gaussian_bound hm hd
  let K := max (2*R*exp (L+1)) (Coupling.coefficient C (1/m))
  have hk : 2*R*exp (L+1) ≤ K := le_max_left _ _
  refine ⟨K,lt_of_lt_of_le (by positivity) hk,?_⟩
  filter_upwards [couple_event hm hB hC ht ht',horizon_event ht] with n hn he
  intro p j b a A x hp hb ha hj hr hu hs hl
  let _ : NeZero n := ⟨hp.hn.ne'⟩
  let J := boundaryHorizon (T n)
  obtain ⟨h₀,h₁,h₂⟩ := he
  have hJ' : 0 < (J:ℝ) := by unfold J; linarith only [h₀,h₁]
  have hJ : 0 < J := by exact_mod_cast hJ'
  obtain ⟨ρ,hρ,hf⟩ := hn hp hr hu
  have hh := restrict_le hm ha hb hB hr hs hl hg hJ (h₂ j hj) hρ hf
  rw [← ofReal_measureReal (μ := standard m n p)]
  apply ENNReal.ofReal_le_ofReal
  refine hh.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))
  have he : R/J * exp (cutoff b a j + L + 1 - cycleTime m j + cycleTime m j/2) =
      R * exp (L+1) / J * exp (cutoff b a j - cycleTime m j/2) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_assoc R,← exp_add]
    congr 3
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [div_le_div_iff₀ hJ' h₀]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ R * exp (L+1)),
    mul_le_mul_of_nonneg_right hk hJ'.le]

theorem mean_mono {F : Fin m → Op n} {v : Fin m → Spike n p}
    (hr : ∀ r, 0 ≤ (v r).rate (F r)) : Monotone (center F v) := by
  intro i k hik
  apply sum_le_sum
  intro r _
  refine sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.pow_le_pow_right (by decide) hik)) ?_
  exact fun _ _ _ => div_nonneg (pow_nonneg (hr r) _) (by positivity)

theorem mean_lower (hr : ∀ u r, 0 ≤ (x u r).rate (A u r))
    (ht : ∀ u r, (4:ℝ)^j * |(x u r).rate (A u r)-1| ≤ 2) :
    MeanLower A x j J m := by
  intro u i hi
  refine le_trans ?_ (mean_mono (hr u) (mem_Icc.mp hi).1)
  have h := score_center (fun r => (by norm_num : (-1:ℝ) ≤ 0).trans (hr u r)) (ht u)
  linarith only [h]

end GraphClustering.Replicate.Paired
end
