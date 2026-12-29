module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.LiminfLimsup

/-!
At the recovery boundary, Appendix D deduces Theorem 2(i) from Lean Lemma 7(i).
The risk below is the error probability for the same estimator at every
tolerance. The index θ ranges over the laws in the supremum in (12).
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open Filter Topology

namespace GraphClustering

/-- The tolerance exp(−αT) at λ = 1, where T = (log n)/6. -/
noncomputable def boundaryTolerance (α : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(α * (Real.log n / 6)))

theorem boundaryTolerance_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (boundaryTolerance α) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((hlog.atTop_div_const (by norm_num : (0 : ℝ) < 6)).const_mul_atTop hα)

/-- One α in (0, 1) suffices for any prescribed positive probability bound. -/
theorem exists_arcsine_bound_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ 2 / Real.pi * Real.arcsin (Real.sqrt α) < δ := by
  have hc : Continuous (fun α : ℝ => 2 / Real.pi * Real.arcsin (Real.sqrt α)) :=
    continuous_const.mul Real.continuous_sqrt.arcsin
  have ht : Tendsto (fun α : ℝ => 2 / Real.pi * Real.arcsin (Real.sqrt α))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hpos : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α := self_mem_nhdsWithin
  have hone : ∀ᶠ α : ℝ in 𝓝[>] 0, α < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  exact (hpos.and (hone.and (ht.eventually (gt_mem_nhds hδ)))).exists

/-- If a single estimator satisfies (12) at the boundary, its probability of
exceeding any fixed positive tolerance tends to zero uniformly over the laws.
For m ≥ 2d this applies to the estimator using the first 2d networks. -/
theorem uniformConsistency_of_arcsine_bound {Θ : Type*} [Nonempty Θ]
    (risk : ℕ → Θ → ℝ → ℝ)
    (hprob : ∀ n θ ε, risk n θ ε ∈ Set.Icc (0 : ℝ) 1)
    (hmono : ∀ n θ, Antitone (risk n θ))
    (hcurve : ∀ α : ℝ, 0 < α → α < 1 →
      limsup (fun n => ⨆ θ, risk n θ (boundaryTolerance α n)) atTop ≤
        2 / Real.pi * Real.arcsin (Real.sqrt α))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ⨆ θ, risk n θ ε) atTop (𝓝 0) := by
  have hbdd (n : ℕ) (e : ℝ) : BddAbove (Set.range fun θ => risk n θ e) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact (hprob n θ e).2
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨θ⟩ := ‹Nonempty Θ›
    exact Eventually.of_forall fun n =>
      hb.trans_le ((hprob n θ ε).1.trans (le_ciSup (hbdd n ε) θ))
  · intro δ hδ
    obtain ⟨α, hα, hα1, hsmall⟩ := exists_arcsine_bound_lt hδ
    have hupper : ∀ᶠ n in atTop, (⨆ θ, risk n θ (boundaryTolerance α n)) ≤ 1 :=
      Eventually.of_forall fun n => ciSup_le fun θ => (hprob n θ _).2
    have hevent := eventually_lt_of_limsup_lt ((hcurve α hα hα1).trans_lt hsmall)
      (isBoundedUnder_of_eventually_le hupper)
    filter_upwards [hevent, (boundaryTolerance_tendsto_zero hα).eventually (gt_mem_nhds hε)]
      with n hn htol
    exact lt_of_le_of_lt (ciSup_mono (hbdd n _) fun θ => hmono n θ htol.le) hn

end GraphClustering
