module

public import PressureOriginalPairEntropy

/-! Histogram estimate from the manuscript. We change the uniform colour law to its
product-sign tilt and compare the resulting atom with a multinomial mode. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

def histCost (δ K ω₀ ω : ℝ) (l : ℕ) := (12/(share δ/4))^3 * exp (loss K ω₀ ω l)

/-- Undoing the tilt produces the exponential of the manuscript objective in the
coordinate z = ρt. The factors being logged stay positive even at t = ±1. -/
theorem undo_eq (hr : 0 < ρ) (hr' : ρ < 1) (he : τ*σ = ρ) (hc : Center ρ ω z)
    (m : ℕ) (g : I → Color) :
    undo m (biased ω) (factor z) (interaction τ σ) (hist g) = exp (value ρ m g z) := by
  have h : 0 < penalty ρ z := lt_of_lt_of_le zero_lt_one (penalty_range hr hr'.le hc.1).1
  have hv (i : Color) : 0 < factor z i := (sub_pos.mpr (hc.1.trans_lt hr')).trans_le
    (factor_range (sub_pos.mpr (hc.1.trans_lt hr')) (by linarith [hc.1]) _).1
  rw [undo,biased_normalizer hr hr' he hc,← hist_prod,value,exp_sub,exp_natCast_mul,
    exp_log h,Real.exp_sum,inv_pow,div_eq_mul_inv,mul_comm]
  simp only [exp_log (hv _)]

/-- For an arbitrary admissible tilt the denominator is the iid colour atom.
The numerator is the atom for independent weighted pairs. -/
theorem ratio (hr : 0 < ρ) (hr' : ρ < 1) (he : τ*σ = ρ)
    (hc : Center ρ ω z) (m l : ℕ) (g : I → Color) :
    permutationMass m (interaction τ σ) g / l.factorial * atom (biased ω) l (hist g) =
      totalMass m (law τ σ (z/ρ)) (hist g) * exp (value ρ m g z) := by
  have hv (i : Color) : 0 < factor z i := (sub_pos.mpr (hc.1.trans_lt hr')).trans_le
    (factor_range (sub_pos.mpr (hc.1.trans_lt hr')) (by linarith [hc.1]) _).1
  have hn : 0 < normalizer (biased ω) (factor z) (interaction τ σ) := by
    rw [biased_normalizer hr hr' he hc]
    exact inv_pos.mpr (zero_lt_one.trans_le (penalty_range hr hr'.le hc.1).1)
  have hw : (0:ℝ) < ways (hist g) := by exact_mod_cast ways_pos _
  have hf : (0:ℝ) < l.factorial := by positivity
  have hshuffle : permutationMass m (interaction τ σ) g =
      totalMass m (interaction τ σ) (hist g) * ways (hist g) := by
    unfold permutationMass totalMass
    refine Eq.trans ?_ ((shuffle g (fun f : Slot m → Color => pairMass (interaction τ σ) f)).trans ?_)
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext; simp
    · apply congrArg (· * (ways (hist g):ℝ))
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext; simp
  rw [← law_eq hr hr' he hc,← undo_eq hr hr' he hc,change_mass _ _ _ hv hn,
    atom,hshuffle]
  field_simp

theorem uniform_ratio (hr : 0 < ρ) (hr' : ρ < 1) (he : τ*σ = ρ)
    (m l : ℕ) (g : I → Color) :
    permutationMass m (interaction τ σ) g / l.factorial * atom (biased 0) l (hist g) =
      totalMass m (law τ σ 0) (hist g) := by
  have hc : Center ρ 0 0 := ⟨by simpa using hr.le,by ring⟩
  simpa [value,factor,penalty] using ratio hr hr' he hc m l g

theorem atom_bound {N : State Color} (hl : 0 < l) (hN : ∑ i, N i = l)
    {ω₀ : ℝ} (h0 : ω₀ < 1) (hb : Balanced (emp l N) (K/√l)) :
    atom (emp l N) l N ≤ exp (loss K ω₀ (avg (emp l N) spin) l) *
      atom (biased (avg (emp l N) spin)) l N := by
  rw [atom,atom,mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (word_mass_bound hl hN h0 hb) (by positivity)

/-- The bounded central prefactor and an explicit subexponential tail for lik:hist.
The estimate applies to every centre, so no limit argument is needed at ±1. -/
theorem histogram_at (ω₀ : ℝ) (h0 : ω₀ < 1) (hl : 0 < l) (hm : 2*m = l)
    (hI : Fintype.card I = l) (g : I → Color) (hb : Balanced (emp l (hist g)) (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ (avg (emp l (hist g)) spin) z) :
    permutationMass m (interaction τ σ) g / l.factorial ≤
      histCost δ K ω₀ (avg (emp l (hist g)) spin) l * exp (value ρ m g z) := by
  let N := hist g
  let ω := avg (emp l N) spin
  have hN : ∑ i, N i = l := (hist_sum g).trans hI
  have hh := emp_sum hl hN
  have hp := word_mass_pos (N := N) hl (biased_lower hh (emp_nonneg _ _))
  have hu : 0 < atom (biased ω) l N := by
    have hw : (0:ℝ) < ways N := by exact_mod_cast ways_pos _
    exact mul_pos (by positivity) (prod_pos fun i _ => hp i)
  have ht' := law_pairs hh (emp_nonneg _ _) hd ht hs hr hr' he hc
  have hv : totalMass m (law τ σ (z/ρ)) N ≤
      (12/(share δ/4))^3 * atom (emp l N) l N :=
    pair_bound (by decide) hl hN ht' hm
  have hs' := share_pos hd
  have hw := hv.trans (mul_le_mul_of_nonneg_left (atom_bound hl hN h0 hb) (by positivity))
  apply le_of_mul_le_mul_right _ hu
  rw [ratio hr (by linarith) he hc,histCost,mul_right_comm _ (exp (value _ _ _ _)),mul_assoc _ (exp (loss _ _ _ _))]
  exact mul_le_mul_of_nonneg_right hw (exp_pos _).le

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

end GraphClustering.PairCount.Original
end
