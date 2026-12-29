module

public import TrialMoment
public import ProbeMaximum

/-! An exponential bound for signed increments over every deterministic interval. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

variable (d : Regime n p) (e : Start p)

/-- The effective sample size, and the multiplier on the alignment. -/
def mass := (n:ℝ)*d.r^3
def factor := √((n:ℝ)*d.r)
def floorVar := 1/(2*d.L)
def offset := factor d*(d.ξ*d.r)
def X (z : Sample n p) (i : ℕ) := factor d * alignAt d e i z
def drift (q : Bool) := driftCost q (floorVar d) (varCap d.L)

/-- The random upper bound is evaluated on every history. Only its
comparison to the increment of X² requires a good remainder check. -/
def delta (q : Bool) : StepFn n p := fun i s t =>
  let x := factor d * align d.a i s
  envelope q d.r d.σ (offset d) x (factor d * ζ d i s t) -
    ((χ q - d.r/2)*x^2 + drift d q*d.r)

def Δ (q : Bool) (z : Sample n p) (j : ℕ) := (trial d e).value (delta d q) j z

theorem factor_pos : 0 < factor d := by
  unfold factor
  have := d.npos
  have := d.rpos
  positivity

theorem factor_sq : (factor d)^2 = (n:ℝ)*d.r :=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) d.rpos.le)

theorem mass_pos : 0 < mass d := by
  exact mul_pos (by exact_mod_cast d.npos) (pow_pos d.rpos _)

theorem floorVar_pos : 0 < floorVar d := by
  have := d.Lpos
  unfold floorVar
  positivity

theorem cap_pos : 0 < varCap d.L := by
  have := d.Lpos
  unfold varCap
  positivity

theorem mdelta (q : Bool) : StepMeasurable (delta d q) := by
  intro k
  have hz : Measurable (fun z : Hist n p × Hist n p => ζ d k z.1 z.2) := mζ d k
  have hx : Measurable (fun z : Hist n p × Hist n p => factor d * align d.a k z.1) :=
    measurable_const.mul (minner measurable_const (measurable_fst.snd.fst.eval (a := k)))
  have h1 := ((measurable_const (a := d.σ)).mul hx).add
    ((measurable_const (a := factor d)).mul hz)
  have h2 := (hx.pow_const 2).add (measurable_const (a := (offset d)^2))
  exact (((measurable_const (a := χ q + d.r/20)).mul (h1.pow_const 2)).add
    ((measurable_const (a := d.r/100)).mul h2)).sub
      (((measurable_const (a := χ q - d.r/2)).mul (hx.pow_const 2)).add
        (measurable_const (a := drift d q*d.r)))

variable {d} {ψ b : ℝ} {q : Bool}

theorem delta_cost (hi : i < d.m) (hband : band q d.r d.σ)
    (hu : (offset d)^2 ≤ floorVar d) (hψ : 0 < ψ) (hψ' : ψ*varCap d.L ≤ 1/100) :
    Cost (trial d e) i (fun s t => ψ * delta d q i s t) 0 := by
  intro s hs
  let x := factor d * align d.a i s
  let A := (χ q - d.r/2)*x^2 + drift d q*d.r
  let f := fun w : ℝ => ex (ψ*(envelope q d.r d.σ (offset d) x (factor d*w) - A))
  change (∫⁻ a, ∫⁻ y, f (ζ d i s (spikeDraw d.a d.K i s a y))
      ∂stdGaussian (E p) ∂stdGaussian (E n)) ≤ ex 0
  have hf : Measurable f := by unfold f envelope ex; fun_prop
  rw [ζ_draw_law d i s hs hi f hf]
  have hn : (0:ℝ) < n := by exact_mod_cast d.npos
  let w := varStep d i s
  have hv : floorVar d ≤ w*n ∧ w*n ≤ varCap d.L := by
    obtain ⟨hl,hr⟩ := ζ_variance d i s hs hi
    exact ⟨(div_le_iff₀ hn).mp hl,(le_div_iff₀ hn).mp hr⟩
  have hw := nonneg_of_mul_nonneg_left ((floorVar_pos d).le.trans hv.1) hn
  have hg : (factor d)^2*w = w*n*d.r := by rw [factor_sq]; ring
  have hm := run_moment q d.rpos d.rsmall d.sig.1 hband hu hv.1 hv.2 hψ hψ' hw hg x
  refine le_trans (le_of_eq ?_) ((ex_shift (b := -(ψ*A)) hm).trans_eq ?_)
  · apply lintegral_congr
    intro y
    apply congrArg ex
    ring
  · change ex (-(ψ*A) + ψ*A) = _
    rw [neg_add_cancel]

theorem delta_tail (hband : band q d.r d.σ)
    (hu : (offset d)^2 ≤ floorVar d) (hψ : 0 < ψ) (hψ' : ψ*varCap d.L ≤ 1/100)
    (J : Finset ℕ) (hJ : J ⊆ range d.m) (t : ℝ) :
    (trial d e).law {z | t ≤ ∑ k ∈ J, Δ d e q z k} ≤ ex (-ψ*t) := by
  have h := (trial d e).block_exp (mdelta d q) d.nbig.le d.pbig.le hJ (t := ψ) (a := 0)
    (fun _ hk => delta_cost e (mem_range.mp (hJ hk)) hband hu hψ hψ')
  have hm : Measurable (fun z => ψ * ∑ k ∈ J, Δ d e q z k) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ => (trial d e).mvalue (mdelta d q) k)
  exact le_trans (measure_mono (fun _ hz => mul_le_mul_of_nonneg_left hz hψ.le))
    (ex_tail hm h (b := ψ*t) (by ring_nf; exact le_rfl))

theorem uniform_intervals {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {p : Ω → ℕ → ℕ → Prop} {ε : ℝ≥0∞}
    (hb : ∀ j i, j ≤ i → i ≤ m → μ {z | ¬ p z j i} ≤ ε) :
    μ {z | ¬ ∀ j i, j ≤ i → i ≤ m → p z j i} ≤ ((m:ℝ≥0∞)+1)^2 * ε := by
  let S := (range (m+1)) ×ˢ (range (m+1))
  let E := fun x : ℕ × ℕ => {z | x.1 ≤ x.2 ∧ ¬ p z x.1 x.2}
  refine le_trans (measure_mono (t := ⋃ x ∈ S, E x) ?_)
    ((measure_biUnion_finset_le _ _).trans ?_)
  · intro z hz
    change ¬ ∀ j i, j ≤ i → i ≤ m → p z j i at hz
    push Not at hz
    obtain ⟨j,i,hji,him,h⟩ := hz
    exact Set.mem_iUnion₂.mpr ⟨(j,i),mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,hji,h⟩
  · refine (sum_le_sum (g := fun _ => ε) ?_).trans_eq ?_
    · intro x hx
      by_cases h : x.1 ≤ x.2
      · exact (measure_mono (s := E x) (fun _ hz => hz.2)).trans
          (hb _ _ h (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hx).2)))
      simp [E,h]
    · simp [S,sq,nsmul_eq_mul]

end GraphClustering.TrialSearch
end
