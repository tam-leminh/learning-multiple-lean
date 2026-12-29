module

public import ProbePrepare

/-! Lemma 26. Simultaneous recursion, conditional Gaussian law and block tests. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {b θ r ξ : ℝ} {m : ℕ}
variable {c : Tuning b θ} {a : Spike n p} {H : Op n}
variable (h : Inputs a H b c.ω r) (u : Scale c n m r ξ)


structure SignalBounds (d : Regime n p) (e : Start p) (θ : ℝ) : Prop where
  increment : StepMeasurable (ζ d)
  predictable : ∀ i, Measurable (varStep d i)
  variance : ∀ i < d.m, ∀ᵐ z ∂(trial d e).law,
    1/(2*d.L)/n ≤ varStep d i ((trial d e).state i z) ∧
      varStep d i ((trial d e).state i z) ≤ (d.L^4 + d.L)/n
  gaussian : ∀ i < d.m, ∀ f : Hist n p → ℝ → ℝ≥0∞, Measurable (Function.uncurry f) →
    (∫⁻ z, f ((trial d e).state i z) (noiseAt d e i z) ∂(trial d e).law) =
      ∫⁻ z, ∫⁻ w, f ((trial d e).state i z) w
        ∂gaussianReal 0 (varStep d i ((trial d e).state i z)).toNNReal ∂(trial d e).law
  recursion : (trial d e).law {z | ¬ Recursion d e θ z} ≤ charge d
  energy : ∀ {J : Finset ℕ}, J ⊆ range d.m → ∀ {v : ℝ}, 0 < v →
    (trial d e).law {z | EnergyMiss d e J v z} ≤
      charge d + 2*ex (-energyRate d.L v * n * J.card * d.r^4)

theorem signal26 (e : Start p) : SignalBounds (regime h u) e θ := by
  let d := regime h u
  refine ⟨mζ d,mvarStep d,?_,fun i hi => ζ_conditional d i e hi,
    rec_bound d e c.accuracy,fun {_} hJ {_} hv => energy_bound d e hJ hv⟩
  intro i hi
  filter_upwards [(trial d e).start_unit] with z hz
  exact ζ_variance d i _ (run_ready _ _ hz (hi.trans d.nbig).le (hi.trans d.pbig)) hi

def NullBounds (c : Tuning b θ) : Prop :=
  ∀ {n p m : ℕ} {H : Op n} {r : ℝ}, Side n p b → Sym H → 0 < r → r ≤ c.r₀ →
    |tr (H^2)/n - 1| ≤ c.ω*r → m ≤ n → m ≤ p → ∀ (e : Start p) {J : Finset ℕ},
    J ⊆ range m → ∀ {v : ℝ}, 0 < v →
    sample n e {z | v*J.card*r^2 ≤ |statistic (clip r c.D H) J z.1 z.2|} ≤
      2 * ex (-energyRate (cap b) v*n*J.card*r^4)

theorem null26 (c : Tuning b θ) : NullBounds c := by
  intro n p m H r hs hH hr hr' ht hm hm' e J hJ v hv
  exact lemma26_null hH c.cone c.dpos hs.hn hs.hp
    (hs.aspect.trans (mul_le_mul_of_nonneg_right (by linarith [c.bounds.1,c.cpos]) (by positivity)))
    hr (hr'.trans c.rsmall)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' c.dpos.le)
      c.cpos.le).trans c.rscale) hv (second_upper hs.hn ht (c.omega hr')) e hm hm' hJ

/-- The constants are chosen before the dimensions, signal, starting law,
horizon and block. The variance factors are 1/(2L) and L⁴+L, with L = 10b².
The prefactor for (93) and (94) is 12. -/
theorem lemma26 (hb : 2 ≤ b) (ht : 0 < θ) (_ht' : θ < 1/8) :
    ∃ c : Tuning b θ, c.κ < 1 ∧
      0 < probRate (cap b) c.D c.ε c.κ ∧
      (∀ v : ℝ, 0 < v → 0 < energyRate (cap b) v) ∧
      (∀ {n p m : ℕ} {a : Spike n p} {H : Op n} {r ξ : ℝ}
        (h : Inputs a H b c.ω r) (u : Scale c n m r ξ) (e : Start p),
        SignalBounds (regime h u) e θ) ∧ NullBounds c := by
  obtain ⟨c⟩ := tuning_exists hb ht
  exact ⟨c,c.klt,probRate_pos c.cpos c.dpos c.epos c.kpos,
    fun _ => energy_pos c.cpos,fun h u e => signal26 h u e,null26 c⟩

end GraphClustering.Probe
end
