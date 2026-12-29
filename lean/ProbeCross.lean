module

public import ProbeStoppedEnergy

/-! A scalar exponential bound for the projection of the new column on
the part of the signal already removed. This avoids a matrix covering argument. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (d : Regime n p)


theorem projection_mgf (x : E n) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (hc : t * ‖x‖^2 ≤ 1/4) :
    (∫⁻ z, ex (t * ⟪x,z⟫^2) ∂stdGaussian (E n)) ≤ ex 1 := by
  let v := EuclideanSpace.basisFun (Fin n) ℝ ⟨0,hn⟩
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one _
  let U : Op n := rankOne ℝ v x
  have hU : ‖U‖ = ‖x‖ := by rw [show U = rankOne ℝ v x from rfl, norm_rankOne,hv,one_mul]
  have hu : adjoint U * U = rankOne ℝ x x := by
    change (adjoint (rankOne ℝ v x)).comp (rankOne ℝ v x) = _
    rw [adjoint_rankOne,rankOne_comp_rankOne,real_inner_self_eq_norm_sq,hv,one_pow,one_smul]
  have h := norm_mgf U ht (by rwa [hU])
  rw [hu,tr_rank,real_inner_self_eq_norm_sq] at h
  refine le_trans (le_of_eq ?_) (h.trans (ex_mono (by linarith)))
  apply lintegral_congr
  intro z
  simp only [U,rankOne_apply,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]

def crossTerm := activePart d (fun i s z => (cross d.a d.K i s z)^2)

theorem mcrossTerm : StepMeasurable (crossTerm d) :=
  mactivePart d (fun i => (mcross d.a d.K measurable_fst measurable_snd i).pow_const 2)

def crossTilt := (n:ℝ)*d.r / (16*d.L^2*d.D^2)
def crossRate (L D κ : ℝ) := κ / (32*L^2*D^2)

theorem cross_bound {s : Hist n p} (hs : Ready i s) (h : Active d i s) :
    crossTilt d * ‖(√n)⁻¹ • compK d.K i s (d.K (removed d.a i s))‖^2 ≤ 1/4 := by
  have hn : (0:ℝ) < n := by exact_mod_cast d.npos
  have hl := d.Lpos
  have hd := d.Dpos
  have hr := d.rpos
  rw [crossTilt,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt hn.le]
  have he : ‖compK d.K i s (d.K (removed d.a i s))‖ ≤ (√d.r/d.D)⁻¹ * (2*d.L) := by
    refine ((compK d.K i s).le_opNorm _).trans ?_
    exact mul_le_mul ((hs.1.squeeze_op d.K).trans d.op) h.krem (norm_nonneg _) (by positivity)
  calc
    _ ≤ (n:ℝ)*d.r/(16*d.L^2*d.D^2) * ((n:ℝ)⁻¹ * ((√d.r/d.D)⁻¹ * (2*d.L))^2) := by gcongr
    _ = _ := by
      rw [inv_div]
      field_simp
      rw [Real.sq_sqrt hr.le]
      ring

theorem cross_draw (i : ℕ) (s : Hist n p) (x : E n) (y : E p) :
    cross d.a d.K i s (spikeDraw d.a d.K i s x y) =
      ⟪(√n)⁻¹ • compK d.K i s (d.K (removed d.a i s)),x⟫ := by
  rw [cross,spike_colNoise,← sym_inner d.symm,compK,
    ← sym_inner (squeeze_sym d.symm i (W s)),gnoise,
    real_inner_smul_right,real_inner_smul_left]

theorem cross_cost (e : Start p) (i : ℕ) :
    Cost (trial d e) i (fun s z => crossTilt d * crossTerm d i s z) 1 := by
  intro s hs
  by_cases h : Active d i s
  · have ht : 0 ≤ crossTilt d := by have := d.rpos; unfold crossTilt; positivity
    change (∫⁻ x, ∫⁻ y, ex (crossTilt d * crossTerm d i s (spikeDraw d.a d.K i s x y))
      ∂stdGaussian (E p) ∂stdGaussian (E n)) ≤ ex 1
    simp only [crossTerm,activePart,ite_eq_left h,cross_draw,lintegral_const,measure_univ,mul_one]
    exact projection_mgf _ d.npos ht (cross_bound d hs h)
  · simp only [crossTerm,activePart,ite_eq_right h,mul_zero,ex_zero,lintegral_const,
      measure_univ,mul_one]
    simpa only [ex_zero] using ex_mono (show (0:ℝ) ≤ 1 by norm_num)

def crossSum (e : Start p) (z : Sample n p) :=
  ∑ k ∈ range d.m, (trial d e).value (crossTerm d) k z

theorem cross_tail (e : Start p) :
    (trial d e).law {z | d.κ*d.r ≤ crossSum d e z} ≤
      ex (-crossRate d.L d.D d.κ*n*d.r^2) := by
  have hn : (0:ℝ) < n := by exact_mod_cast d.npos
  have hL := d.Lpos
  have hD := d.Dpos
  have hr := d.rpos
  have ht : 0 < crossTilt d := by unfold crossTilt; positivity
  have hm : Measurable (fun z => crossTilt d * crossSum d e z) :=
    (measurable_const (a := crossTilt d)).mul (Finset.measurable_sum _
      fun k _ => (trial d e).mvalue (mcrossTerm d) k)
  have hc := (trial d e).block_exp (mcrossTerm d) d.nbig.le d.pbig.le
    (Finset.Subset.refl (range d.m)) (fun i _ => cross_cost d e i)
  refine (measure_mono (show {z | d.κ*d.r ≤ crossSum d e z} ⊆
    {z | crossTilt d * (d.κ*d.r) ≤ crossTilt d * crossSum d e z} from
      fun _ hz => mul_le_mul_of_nonneg_left hz ht.le)).trans (ex_tail hm hc ?_)
  rw [card_range,mul_one,crossRate,crossTilt]
  field_simp
  linarith [d.horizon]

end GraphClustering.Probe
end
