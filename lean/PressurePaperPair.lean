module

public import PressurePaperPairCost
public import PressurePaperDenom

/-! The manuscript histogram calculation using separate uniform-colour denominator
and binomial-mixture numerator estimates. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Paper

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

variable {ω₀ : ℝ}

theorem histogram_at (ω₀ : ℝ) (h0 : ω₀ < 1) (hl : 0 < l) (hm : 2*m = l)
    (hI : Fintype.card I = l) (g : I → Color) (hb : Balanced (emp l (hist g)) (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ (avg (emp l (hist g)) spin) z) :
    permutationMass m (interaction τ σ) g / l.factorial ≤
      histCost δ K ω₀ (avg (emp l (hist g)) spin) l * exp (value ρ m g z) := by
  let ω := avg (emp l (hist g)) spin
  let B := atom (Original.biased ω) l (hist g)
  have hB : 1 / (exp 1 ^ 4 * √l ^ 3 * exp (Original.loss K ω₀ ω l)) ≤ B := by
    have hd' := Original.paper_denominator hl hI g h0 hb
    unfold B
    rw [Original.uniform_atom hl hI g]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd' (exp_pos _).le)
    change _ = exp (l * Original.information ω) *
      (exp (-(l:ℝ)*Original.information ω - Original.loss K ω₀ ω l) / _)
    rw [← mul_div_assoc,← exp_add,show (l:ℝ)*Original.information ω +
      (-(l:ℝ)*Original.information ω - Original.loss K ω₀ ω l) =
      -Original.loss K ω₀ ω l by ring,exp_neg]
    ring
  have hu : totalMass m (Original.law τ σ (z/ρ)) (hist g) ≤ histCost δ K ω₀ ω l * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (histCost_pos _ _ _ hd h0).le)
    unfold histCost Original.loss
    by_cases hw : |ω| ≤ ω₀
    · rw [ite_eq_left hw,ite_eq_left hw,coreCost]
      have hn := numerator m (hist g) h0 hw hd ht hs hr hr' he hc
      refine hn.trans (le_trans (b := numeratorCost δ ω₀ / √l ^ 3) ?_ (le_of_eq ?_))
      · have he' : (2:ℝ)*m = l := by exact_mod_cast hm
        rw [he']
        exact div_le_div_of_nonneg_left (numeratorCost_pos hd h0).le (by positivity)
          (by gcongr; linarith)
      · field_simp
    · rw [ite_eq_right hw,ite_eq_right hw]
      have hx := Original.outer_atomCost δ K hl (not_le.mp hw)
      rw [Original.atomCost,ite_eq_right hw] at hx
      refine (numerator_global _ _ hd ht hs hr hr' he hc).trans ?_
      exact le_trans (le_of_eq (by field_simp))
        (mul_le_mul_of_nonneg_right hx (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < B from lt_of_lt_of_le (by positivity) hB)
  rw [Original.ratio hr (by linarith) he hc,mul_right_comm _ (exp (value _ _ _ _))]
  exact mul_le_mul_of_nonneg_right hu (exp_pos _).le

theorem histogram (ω₀ : ℝ) (h0 : ω₀ < 1) (hl : 0 < l) (hm : 2*m = l)
    (hI : Fintype.card I = l) (g : I → Color) (hb : Balanced (emp l (hist g)) (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) :
    ∃ z, Center ρ (avg (emp l (hist g)) spin) z ∧
      permutationMass m (interaction τ σ) g ≤
        (l.factorial:ℝ) * histCost δ K ω₀ (avg (emp l (hist g)) spin) l *
          exp (value ρ m g z) := by
  have hh := emp_sum hl ((hist_sum g).trans hI)
  obtain ⟨z,hc⟩ := center_exists hr (avg_spin (emp_nonneg _ _) hh)
  refine ⟨z,hc,?_⟩
  rw [mul_assoc,mul_comm (l.factorial:ℝ)]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < l.factorial)).mp
    (histogram_at ω₀ h0 hl hm hI g hb hd ht hs hr hr' he hc)

end GraphClustering.PairCount.Paper
end
