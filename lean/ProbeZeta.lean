module

public import ProbeSignals

/-! A centered Gaussian increment defined entirely from the projected products.
On inactive steps we read an unused unit direction from the row noise. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (d : Regime n p)

variable (i : ℕ) (s : Hist n p)

def backup := normalize (i+1) (Q s) 0

theorem backup_spec (hs : Ready i s) (hi : i+1 < p) :
    backup i s ∈ free (i+1) (Q s) ∧ ‖backup i s‖ = 1 :=
  normalize_spec hs.2 hi (by intro j _; simp)

def ζ (z : Hist n p) :=
  if Active d i s then
    d.a.right * ⟪d.a.s,colNoise d.a d.K i s z⟫ + ⟪d.a.t,rowNoise d.a i s z⟫
  else ⟪backup i s,rowNoise d.a i s z⟫

def noiseL := if Active d i s then d.a.right • compK d.K i s d.a.s else (0 : E n)
def noiseR := if Active d i s then rightP i s d.a.t else backup i s
def varStep := ‖(√n)⁻¹ • noiseL d i s‖^2 + ‖(√p)⁻¹ • noiseR d i s‖^2

theorem ζ_draw (hs : Ready i s) (hi : i+1 < p) (x : E n) (y : E p) :
    ζ d i s (spikeDraw d.a d.K i s x y) =
      ⟪(√n)⁻¹ • noiseL d i s,x⟫ + ⟪(√p)⁻¹ • noiseR d i s,y⟫ := by
  rw [ζ,spike_colNoise,spike_rowNoise,noiseL,noiseR]
  by_cases h : Active d i s
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,compK,← sym_inner (squeeze_sym d.symm i (W s)),
      rightP,← cut_symm]
    simp only [gnoise,real_inner_smul_left,real_inner_smul_right]
    ring
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,smul_zero,inner_zero_left,zero_add,
      rightP,← cut_symm,cut_free (backup_spec i s hs hi).1,gnoise,
      real_inner_smul_left,real_inner_smul_right]

theorem mbackup {Ω : Type} [MeasurableSpace Ω] {f : Ω → Hist n p} (hf : Measurable f) :
    Measurable (fun u => backup i (f u)) := by
  change Measurable (Function.uncurry (normalize (n := p) (i+1)) ∘
    fun u => ((f u).2.1,(0 : E p)))
  exact (normalize_measurable (n := p) (i+1)).comp (hf.snd.fst.prodMk (measurable_const (a := (0 : E p))))

theorem mζ : StepMeasurable (ζ d) := by
  intro k
  have h : Measurable (fun z : Hist n p × Hist n p => rowNoise d.a k z.1 z.2) :=
    mrowNoise d.a measurable_fst measurable_snd k
  have h' : Measurable (fun z : Hist n p × Hist n p => colNoise d.a d.K k z.1 z.2) :=
    mcolNoise d.a d.K measurable_fst measurable_snd k
  exact Measurable.ite (mactive d measurable_fst k)
    (((measurable_const (a := d.a.right)).mul (minner measurable_const h')).add
      (minner measurable_const h))
    (minner (mbackup k measurable_fst) h)

theorem mvarStep : Measurable (varStep d i) := by
  have hl : Measurable (noiseL d i) :=
    Measurable.ite (mactive d measurable_id i)
      ((mapply (mcompK (measurable_const (a := d.K)) measurable_id i)
        (measurable_const (a := d.a.s))).const_smul d.a.right) measurable_const
  have hr : Measurable (noiseR d i) :=
    Measurable.ite (mactive d measurable_id i) (mapply (mright measurable_id i)
      (measurable_const (a := d.a.t))) (mbackup i measurable_id)
  exact (((hl.const_smul (√n)⁻¹).norm).pow_const 2).add
    (((hr.const_smul (√p)⁻¹).norm).pow_const 2)

theorem scaled_sq (x : E n) :
    ‖(√n)⁻¹ • x‖ ^ 2 = ‖x‖^2 / n := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt (by positivity),
    div_eq_mul_inv,mul_comm]

theorem ζ_variance (hs : Ready i s) (hi : i < d.m) :
    1/(2*d.L)/n ≤ varStep d i s ∧ varStep d i s ≤ (d.L^4 + d.L)/n := by
  have hp : i+1 < p := by have := d.pbig; omega
  have hL := d.Lpos
  have hn : (0:ℝ) < n := by exact_mod_cast d.npos
  have hj : (0:ℝ) < p := by exact_mod_cast d.ppos
  have hl : ‖noiseL d i s‖^2 ≤ d.L^4 := by
    unfold noiseL
    split
    · rename_i h
      rw [norm_smul,Real.norm_eq_abs,show d.L^4 = (d.L*d.L)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul d.right (h.fs hs) (norm_nonneg _) hL.le) _
    · simp [pow_nonneg hL.le]
  have hr : 1/2 ≤ ‖noiseR d i s‖^2 ∧ ‖noiseR d i s‖^2 ≤ 1 := by
    unfold noiseR
    split
    · rename_i h
      rw [spent_eq _ _ _ hs d.unit]
      constructor <;> linarith [spent_nonneg d.a i s,h.primary.2,d.kr]
    · rw [(backup_spec i s hs hp).2]
      norm_num
  rw [varStep,scaled_sq,scaled_sq]
  constructor
  · refine le_trans (b := (1/2 : ℝ)/p) ?_ ((div_le_div_of_nonneg_right hr.1 hj.le).trans
      (le_add_of_nonneg_left (by positivity)))
    field_simp
    linarith [d.reverse]
  · rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_right hl hn.le)
      ((div_le_div_of_nonneg_right hr.2 hj.le).trans (by field_simp; linarith [d.aspect]))

theorem ζ_draw_law (hs : Ready i s) (hi : i < d.m)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f (ζ d i s (spikeDraw d.a d.K i s x y))
      ∂stdGaussian (E p) ∂stdGaussian (E n)) =
        ∫⁻ w, f w ∂gaussianReal 0 (varStep d i s).toNNReal := by
  have hp : i+1 < p := by have := d.pbig; omega
  let u := (√n)⁻¹ • noiseL d i s
  let v := (√p)⁻¹ • noiseR d i s
  have hm : Measurable (fun z : E n × E p => ⟪u,z.1⟫ + ⟪v,z.2⟫) := by fun_prop
  have hh : Measurable (fun z : E n × E p => f (⟪u,z.1⟫ + ⟪v,z.2⟫)) := hf.comp hm
  rw [varStep,← linear_law u v,lintegral_map hf hm,lintegral_prod _ hh.aemeasurable]
  simp only [ζ_draw d i s hs hp,u,v]

/-- Conditional Gaussianity against every test of the earlier history and
the new increment. This is the distributional assertion in Lemma 26(i). -/
theorem ζ_conditional (e : Start p) (hi : i < d.m)
    (f : Hist n p → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ z, f ((trial d e).state i z) ((trial d e).value (ζ d) i z) ∂(trial d e).law) =
      ∫⁻ z, ∫⁻ w, f ((trial d e).state i z) w
        ∂gaussianReal 0 (varStep d i ((trial d e).state i z)).toNNReal ∂(trial d e).law := by
  have hm : Measurable (Function.uncurry (fun s t => f s (ζ d i s t))) :=
    hf.comp (measurable_fst.prodMk (mζ d i))
  unfold Trial.value
  rw [(trial d e).step i _ hm (hi.trans d.nbig) (hi.trans d.pbig)]
  apply lintegral_congr_ae
  filter_upwards [(trial d e).start_unit] with z hz
  exact ζ_draw_law d i _ (run_ready _ _ hz (hi.trans d.nbig).le (hi.trans d.pbig)) hi _
    (hf.comp (measurable_const.prodMk measurable_id))

end GraphClustering.Probe
end
