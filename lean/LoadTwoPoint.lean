module

public import Lemma13
public import GraphRisk
public import CouplingCommon

/-!
Theorem 5(i), lower bound. Two laws with the same supplied values use
the same randomized rule. Their common submeasure retains at least half
the mass. Completing the square there bounds both risks together.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace GraphClustering.GraphSample
open Inference LocalLaw

variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
variable {ℓ n p m : ℕ} {b l : ℝ}

private theorem loss_mono [SFinite μ] [SFinite ν] (h : μ ≤ ν) (e : Estimator Ω) (c : ℝ) :
    squaredLoss μ e c ≤ squaredLoss ν e c := by
  have hprod : μ ⊗ₘ e.random ≤ ν ⊗ₘ e.random := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.compProd_apply hs,Measure.compProd_apply hs]
    exact lintegral_mono' h le_rfl
  exact lintegral_mono' hprod le_rfl

theorem two_point_loss [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (htv : Cycle.eventTV μ ν ≤ 1/2) (e : Estimator Ω) (c d : ℝ) :
    ENNReal.ofReal ((c-d)^2/8) ≤ max (squaredLoss μ e c) (squaredLoss ν e d) := by
  obtain ⟨ρ,hμ,hν,hρ⟩ := Coupling.common μ ν
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hμ
  have hp : ENNReal.ofReal (1/2) ≤ ρ Set.univ := by
    have hr : (1:ℝ)/2 ≤ ρ.real Set.univ := by linarith
    exact (ENNReal.ofReal_le_ofReal hr).trans (ENNReal.ofReal_toReal_le)
  have hl : ENNReal.ofReal ((c-d)^2/8) + ENNReal.ofReal ((c-d)^2/8) ≤
      squaredLoss μ e c + squaredLoss ν e d := by
    apply le_trans _ (add_le_add (loss_mono hμ e c) (loss_mono hν e d))
    calc
      _ = ENNReal.ofReal ((c-d)^2/2) * ENNReal.ofReal (1/2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal ((c-d)^2/2) * ρ Set.univ := mul_le_mul_right hp _
      _ = ∫⁻ _w, ENNReal.ofReal ((c-d)^2/2) ∂ρ ⊗ₘ e.random := by
        rw [lintegral_const,Measure.compProd_apply_univ]
      _ ≤ _ := by
        unfold squaredLoss
        rw [← lintegral_add_left ((e.measurable.sub_const c).pow_const 2).ennreal_ofReal]
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (2*e.output w-c-d)])
  by_contra! h
  exact (not_lt_of_ge hl) (ENNReal.add_lt_add (max_lt_iff.mp h).1 (max_lt_iff.mp h).2)

theorem two_point_mse {P Q : Population ℓ} {F : Classes ℓ} {g : Cube.Given}
    [IsProbabilityMeasure (law P m n p)] [IsProbabilityMeasure (law Q m n p)]
    (hP : P ∈ F.atLevel l) (hQ : Q ∈ F.atLevel l)
    (hinfo : CandidateNet.supplied g P = CandidateNet.supplied g Q)
    (htv : Cycle.eventTV (law P m n p) (law Q m n p) ≤ 1/2) :
    ENNReal.ofReal ((P.covariance - Q.covariance)^2/8) ≤ mse F g m n p l := by
  refine le_iInf fun f => ?_
  apply (two_point_loss htv (f (CandidateNet.supplied g P)) P.covariance Q.covariance).trans
  refine max_le (le_iSup_of_le P (le_iSup_of_le hP le_rfl)) ?_
  rw [hinfo]
  exact le_iSup_of_le Q (le_iSup_of_le hQ le_rfl)

/-- Fixed subcritical level, uniformly over all sample counts and all
dimension pairs in the specified aspect interval. -/
theorem subcritical_lower (F : Classes ℓ) (g : Cube.Given)
    (hl : 0 < l) (hl' : l < 1) (hb : 1 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Probe.Side n p b →
      ∀ m : ℕ, 0 < m → ENNReal.ofReal (c/m) ≤ mse F g m n p l := by
  have hsize := F.size
  let _ : NeZero ℓ := ⟨by omega⟩
  obtain ⟨r,c,Q,hr,hQ,hinfo,hbound⟩ := lemma13 F hl hl'
  obtain ⟨C,hC,hbnd⟩ := hbound b hb
  let d := min r (1/(2*C))
  have hd : 0 < d := lt_min hr (by positivity)
  have hdr : d ≤ r := min_le_left _ _
  have hdc : C*d ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*C)).mp
      (show d ≤ 1/(2*C) from min_le_right _ _)
    linarith
  refine ⟨d^2/8,by positivity,?_⟩
  filter_upwards [hbnd,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*F.R^2/F.δ))] with n hn hbox
  intro p hside m hm
  let t := d/√(m:ℝ)
  have hs : (0:ℝ) ∈ Set.Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  have hm1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have ht0 : 0 < t := by unfold t; positivity
  have ht : t ∈ Set.Icc (-r) r :=
    ⟨(neg_nonpos.mpr hr.le).trans ht0.le,(div_le_self hd.le hm1).trans hdr⟩
  obtain ⟨hP,hc⟩ := hQ 0 hs
  obtain ⟨hR,hd'⟩ := hQ t ht
  have htv := hn p hside m hm 0 t hs ht
  have he : C * √(m:ℝ) * |0 - t| = C*d := by
    rw [zero_sub,abs_neg,abs_of_pos ht0,mul_assoc]
    unfold t
    field_simp
  rw [he] at htv
  have := original_prob (Q 0) p F.positive (F.box _ hP.1) hbox
  have := original_prob (Q t) p F.positive (F.box _ hR.1) hbox
  have := graph_prob (Q 0) m n p
  have := graph_prob (Q t) m n p
  apply le_trans _ (two_point_mse hP hR (hinfo g _ _ hs ht) (htv.trans hdc))
  rw [hc,hd',sub_zero,sub_sub_cancel]
  unfold t
  rw [div_pow,sq_sqrt (by positivity),div_right_comm]

end GraphClustering.GraphSample
end

