module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Appendix J, proof of Lean Lemma 9, Step 2. At λ = 1 the extra exponential
factor for λ > 1 in (18) is one. We take the two horizon ratios as inputs.
-/

@[expose] public section

open Filter Real
open scoped Topology

namespace GraphClustering

/-- The second term of (18) up to its constant prefactor, with s = s_J,
t = t_J and κ_J = L + ζ s_J for J positive. -/
noncomputable def innermostTerm (m d : ℕ) (L T s t : ℝ) : ℝ :=
  (1 + T) ^ m * exp (m * T - t / 2 - d * s + (L + ((d : ℝ) - m / 2) / 4 * s))

/-- The polynomial factor in the bound on the innermost ball is absorbed
by exponential decay for m < 2d. The horizon ratios need no prescribed rate. -/
theorem innermostTerm_tendsto_zero {m d : ℕ} (hmd : m < 2 * d) (L : ℝ)
    {T s t : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hs : Tendsto (fun n => s n / T n) atTop (𝓝 1))
    (ht : Tendsto (fun n => t n / T n) atTop (𝓝 (m : ℝ))) :
    Tendsto (fun n => innermostTerm m d L (T n) (s n) (t n)) atTop (𝓝 0) := by
  let ζ := ((d : ℝ) - m / 2) / 4
  have hlog : Tendsto (fun n => log (1 + T n) / T n) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n => 1 + T n) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one) hT
    refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      hshift).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply, pow_one, one_mul, show 1 + T n + -1 = T n by ring]
  -- Divide the logarithm of the whole term by T. Its limit is −3ζ.
  have hm : Tendsto (fun _ : ℕ => (m : ℝ)) atTop (𝓝 (m : ℝ)) := tendsto_const_nhds
  have hscaled := (hlog.const_mul (m : ℝ)).add (((hm.sub (ht.div_const 2)).sub
    (hs.const_mul (d : ℝ))).add ((hT.const_div_atTop L).add (hs.const_mul ζ)))
  have hneg : (m : ℝ) * 0 + (m - (m : ℝ) / 2 - d * 1 + (0 + ζ * 1)) < 0 := by
    have hgap : (m : ℝ) < 2 * d := by exact_mod_cast hmd
    unfold ζ
    linarith
  refine (Real.tendsto_exp_atBot.comp (hscaled.neg_mul_atTop hneg hT)).congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply, innermostTerm, ζ]
  rw [show (1 + T n) ^ m = exp ((m : ℝ) * log (1 + T n)) by
    rw [Real.exp_natCast_mul, Real.exp_log (by positivity)], ← Real.exp_add]
  congr 1
  field_simp

end GraphClustering
