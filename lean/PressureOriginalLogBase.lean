module

public import PressureConditional
public import PressureOriginalMuBase
public import PressureOriginalMeshBase
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Appendix R, Lean Lemma 25, Step 4. Differentiate the logarithm of the
conditional hyperbolic cosine integral with respect to the first loading.
Local domination on a compact rectangle suffices for all real fields. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace GraphClustering.Pressure.Original

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def logCosh (ν : Measure ℝ) (k : ℕ) (h b z : ℝ) :=
  log (∫ y, cosh (k*h + b*z*y) ∂ν)

theorem cosh_integral_one (hs : supported ν) (k : ℕ) (h b z : ℝ) :
    1 ≤ ∫ y, cosh (k*h + b*z*y) ∂ν := by
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono (μ := ν) (integrable_const (1:ℝ))
      (loading_integrable hs (show Continuous (fun y => cosh (k*h+b*z*y)) by fun_prop))
      (fun y => show 1 ≤ cosh (k*h+b*z*y) by
        rw [Real.cosh_eq]
        linarith [Real.add_one_le_exp (k*h+b*z*y),Real.add_one_le_exp (-(k*h+b*z*y))]))

private theorem cosh_slope (hs : supported ν) (k : ℕ) (h b z : ℝ) :
    HasDerivAt (fun x => ∫ y, cosh (k*h+b*x*y) ∂ν)
      (∫ y, sinh (k*h+b*z*y)*(b*y) ∂ν) z ∧
    ContinuousAt (fun x => ∫ y, sinh (k*h+b*x*y)*(b*y) ∂ν) z := by
  let F (x y : ℝ) := cosh (k*h+b*x*y)
  let G (x y : ℝ) := sinh (k*h+b*x*y)*(b*y)
  let S := Set.Icc (z-1) (z+1)
  have hn : S ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
  have hf (x : ℝ) : Continuous (F x) := by unfold F; fun_prop
  have hg (x : ℝ) : Continuous (G x) := by unfold G; fun_prop
  have hc : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by unfold G; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := z-1) (b := z+1) |>.prod
    (isCompact_Icc (a := (0:ℝ)) (b := √2))).exists_bound_of_continuousOn hc.continuousOn
  have hb (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (√2)) :
      ‖G x y‖ ≤ C := hC (x,y) ⟨hx,hy⟩
  constructor
  · refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hn
      (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
      (loading_integrable hs (hf z)) (hg z).aestronglyMeasurable
      (hs.mono fun y hy x hx => hb x hx y hy) (integrable_const C) ?_).2
    refine ae_of_all _ fun y x _ => ?_
    have hd := (((hasDerivAt_id' x).const_mul b).mul_const y).const_add (k*h)
    simpa only [mul_one,Function.comp_def] using (cosh_deriv _).comp x hd
  · exact tendsto_integral_filter_of_dominated_convergence (F := G) (f := G z) (fun _ => C)
      (Eventually.of_forall fun x => (hg x).aestronglyMeasurable)
      (Eventually.mono hn fun x hx => hs.mono (hb x hx)) (integrable_const C)
      (ae_of_all _ fun y =>
        (show Continuous (fun x => G x y) by unfold G; fun_prop).continuousAt)

theorem logCosh_slope (hs : supported ν) (k : ℕ) (h b z : ℝ) :
    HasDerivAt (logCosh ν k h b)
      ((∫ y, sinh (k*h+b*z*y)*(b*y) ∂ν)/(∫ y, cosh (k*h+b*z*y) ∂ν)) z :=
  (cosh_slope hs k h b z).1.log (zero_lt_one.trans_le (cosh_integral_one hs k h b z)).ne'

theorem logCosh_hasDerivAt (hs : supported ν) (k : ℕ) (h b z : ℝ) :
    HasDerivAt (logCosh ν k h b) (deriv (logCosh ν k h b) z) z :=
  (logCosh_slope hs k h b z).differentiableAt.hasDerivAt

theorem logCosh_continuous_deriv (hs : supported ν) (k : ℕ) (h b : ℝ) :
    Continuous (deriv (logCosh ν k h b)) := by
  rw [funext fun z => (logCosh_slope hs k h b z).deriv]
  exact continuous_iff_continuousAt.mpr fun z =>
    (cosh_slope hs k h b z).2.div (cosh_slope hs k h b z).1.continuousAt
      (zero_lt_one.trans_le (cosh_integral_one hs k h b z)).ne'

end GraphClustering.Pressure.Original
end
