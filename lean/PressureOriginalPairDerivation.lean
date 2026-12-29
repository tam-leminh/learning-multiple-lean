module

public import PressureOriginalPairAtoms

/-! Derive the two regimes of lik:hist from the separate atom estimates.
Here t is the manuscript tilt, while Center uses z = ρt = tanh h*. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

variable {ω₀ : ℝ}

def overlap (ρ t : ℝ) := (1+ρ)*t/(1+ρ*t^2)

theorem overlap_strict (hr : 0 < ρ) (hr' : ρ < 1) :
    StrictMonoOn (overlap ρ) (Set.Icc (-1:ℝ) 1) := by
  intro x hx y hy h
  have hu : x*y ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hx)).trans (abs_le.mpr hy)
  have hv : 0 < (1+ρ)*(y-x)*(1-ρ*(x*y)) := by
    have : 0 < 1-ρ*(x*y) := by nlinarith
    exact mul_pos (mul_pos (by positivity) (sub_pos.mpr h)) this
  rw [overlap,overlap,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem center_parameter (hr : 0 < ρ) (hc : Center ρ ω z) :
    z/ρ ∈ Set.Icc (-1:ℝ) 1 ∧ ω = overlap ρ (z/ρ) := by
  constructor
  · exact abs_le.mp (by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact hc.1)
  · rw [overlap,eq_div_iff (by positivity)]
    field_simp
    linarith [hc.2]

theorem overlap_onto (hr : 0 < ρ) (hr' : ρ < 1) (hw : |ω| ≤ 1) :
    ∃! t, t ∈ Set.Icc (-1:ℝ) 1 ∧ ω = overlap ρ t := by
  obtain ⟨z,hz⟩ := center_exists hr hw
  have ht := center_parameter hr hz
  exact ⟨_,ht,fun _ hu =>
    (overlap_strict hr hr').injOn hu.1 ht.1 (hu.2.symm.trans ht.2)⟩

/-- The original two regimes from conditioning the uniform pairing on the histogram.
The central coefficient is constant and the logarithm of the outer coefficient is
bounded by 4 + 2 K √l + (3/2) log l. -/
def atomCost (δ K ω₀ ω : ℝ) (l : ℕ) :=
  if |ω| ≤ ω₀ then
    (12/(share δ/4))^3 * exp 1 / (√((1-ω₀)/8) ^ 4) * (exp 1 ^ 4 * exp (4*K^2/(1-ω₀)))
  else
    exp 1 ^ 4 * √l ^ 3 * exp (2*K*√l)

theorem histogram_from_atoms (ω₀ : ℝ) (h0 : ω₀ < 1) (hl : 0 < l) (hm : 2*m = l)
    (hI : Fintype.card I = l) (g : I → Color) (hb : Balanced (emp l (hist g)) (K/√l))
    (hlarge : 4*K ≤ (1-ω₀)*√l) (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ)
    (hr : 0 < ρ) (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ)
    (hc : Center ρ (avg (emp l (hist g)) spin) z) :
    permutationMass m (interaction τ σ) g / l.factorial ≤
      atomCost δ K ω₀ (avg (emp l (hist g)) spin) l * exp (value ρ m g z) := by
  let ω := avg (emp l (hist g)) spin
  let B := atom (biased ω) l (hist g)
  have hh := emp_sum hl ((hist_sum g).trans hI)
  have hs' := share_pos hd
  have hv : 0 < (1-ω₀)/8 := by linarith
  have hB : 1 / (exp 1 ^ 4 * √l ^ 3 * exp (loss K ω₀ ω l)) ≤ B := by
    have hd' := denominator hl hI g h0 hb
    unfold B
    rw [uniform_atom hl hI g]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd' (exp_pos _).le)
    change _ = exp (l * information ω) *
      (exp (-(l:ℝ)*information ω - loss K ω₀ ω l) / _)
    rw [← mul_div_assoc,← exp_add,show (l:ℝ)*information ω +
      (-(l:ℝ)*information ω - loss K ω₀ ω l) = -loss K ω₀ ω l by ring,exp_neg]
    ring
  have hu : totalMass m (law τ σ (z/ρ)) (hist g) ≤ atomCost δ K ω₀ ω l * B := by
    have hu : 0 ≤ atomCost δ K ω₀ ω l := by unfold atomCost; split <;> positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hu)
    unfold atomCost loss
    by_cases hw : |ω| ≤ ω₀
    · rw [ite_eq_left hw,ite_eq_left hw]
      refine (numerator hl hm hI g h0 hb hw hlarge hd ht hs hr hr' he hc).trans_eq ?_
      field_simp
    · rw [ite_eq_right hw,ite_eq_right hw]
      refine (numerator_global _ _ hh (emp_nonneg _ _) hd ht hs hr hr' he hc).trans_eq ?_
      field_simp
  apply le_of_mul_le_mul_right _ (show 0 < B from lt_of_lt_of_le (by positivity) hB)
  rw [ratio hr (by linarith) he hc,mul_right_comm _ (exp (value _ _ _ _))]
  exact mul_le_mul_of_nonneg_right hu (exp_pos _).le

theorem outer_atomCost (δ K : ℝ) (hl : 0 < l) (hw : ω₀ < |ω|) :
    atomCost δ K ω₀ ω l ≤ exp ((7+2*K)*√l) := by
  have hu : 1 ≤ √l := one_le_sqrt.mpr (by exact_mod_cast hl)
  have hv : √l ≤ exp (√l) := by linarith [add_one_le_exp (√l)]
  rw [atomCost,ite_eq_right (not_le.mpr hw)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) hv 3)
    (by positivity : 0 ≤ exp 1 ^ 4)) (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith

theorem outer_sublinear (c : ℝ) :
    Tendsto (fun l : ℕ => (c*√l)/(l:ℝ)) atTop (𝓝 0) := by
  have ht := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := ht.inv_tendsto_atTop.const_mul c
  rw [mul_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with l hl
  change c * (√l)⁻¹ = _
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem core_eventually (K : ℝ) (h0 : ω₀ < 1) :
    ∀ᶠ l : ℕ in atTop, 4*K ≤ (1-ω₀)*√l := by
  have ht : Tendsto (fun l : ℕ => √l) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (4*K/(1-ω₀)))] with l hl
  rw [mul_comm (1-ω₀)]
  exact (div_le_iff₀ (by linarith : 0 < 1-ω₀)).mp hl

theorem outer_uniform (δ : ℝ) {C : ℝ} (hC : 0 < C) (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 0 < l → (l:ℝ) ≤ C*n →
      ∀ ω, ω₀ < |ω| → atomCost δ K ω₀ ω l ≤ exp (ε*n) := by
  have h := (outer_sublinear ((7+2*K)*√C)).eventually (gt_mem_nhds hε)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  intro l hl hu ω hw
  refine (outer_atomCost δ K hl hw).trans (exp_le_exp.mpr ?_)
  have hx := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn
  have hh := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) (by positivity : 0 ≤ 7+2*K)
  rw [sqrt_mul hC.le] at hh
  linarith

end GraphClustering.PairCount.Original
end
