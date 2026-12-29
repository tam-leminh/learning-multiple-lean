module

public import ProbeNorm

/-! High probability controls on each active step. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (d : Regime n p)

variable (i : ℕ) (s z : Hist n p)

def ColOK :=
  |‖raw d.K i s z‖-1| ≤ d.ε*d.r ∧
  |⟪d.a.s,colNoise d.a d.K i s z⟫| ≤ d.ξ*d.r ∧
  |⟪d.K d.a.s,colNoise d.a d.K i s z⟫| ≤ d.ξ*d.r ∧
  ‖d.K (colNoise d.a d.K i s z)‖ ≤ d.L

def RowOK :=
  |⟪d.a.t,rowNoise d.a i s z⟫| ≤ d.ξ*d.r ∧
  (|hit d.a i z| ≤ 4*d.G*d.r → |‖B z i‖-1| ≤ d.ε*d.r)

def Good := ColOK d i s z ∧ RowOK d i s z

theorem mcolOK : MeasurableSet {w : Hist n p × Hist n p | ColOK d i w.1 w.2} := by
  have h : Measurable (fun w : Hist n p × Hist n p => colNoise d.a d.K i w.1 w.2) :=
    mcolNoise _ _ measurable_fst measurable_snd _
  have hr : Measurable (fun w : Hist n p × Hist n p => raw d.K i w.1 w.2) :=
    mraw _ measurable_fst measurable_snd _
  exact (measurableSet_le (mabs (hr.norm.sub (measurable_const (a := (1:ℝ))))) measurable_const).inter
    ((measurableSet_le (mabs (minner (measurable_const (a := d.a.s)) h)) measurable_const).inter
    ((measurableSet_le (mabs (minner (measurable_const (a := d.K d.a.s)) h)) measurable_const).inter
    (measurableSet_le (d.K.continuous.measurable.comp h).norm measurable_const)))

theorem mrowOK : MeasurableSet {w : Hist n p × Hist n p | RowOK d i w.1 w.2} := by
  have h : Measurable (fun w : Hist n p × Hist n p => rowNoise d.a i w.1 w.2) :=
    mrowNoise _ measurable_fst measurable_snd _
  have hw : Measurable (fun w : Hist n p × Hist n p => hit d.a i w.2) :=
    minner measurable_const (measurable_snd.fst.eval (a := i))
  have hb : Measurable (fun w : Hist n p × Hist n p => B w.2 i) :=
    measurable_snd.snd.snd.snd.eval
  simp only [RowOK,imp_iff_not_or]
  exact (measurableSet_le (mabs (minner (measurable_const (a := d.a.t)) h)) measurable_const).inter
    ((measurableSet_le (mabs hw) measurable_const).compl.union
      (measurableSet_le (mabs (hb.norm.sub (measurable_const (a := (1:ℝ))))) measurable_const))

theorem mgood : MeasurableSet {w : Hist n p × Hist n p | Good d i w.1 w.2} :=
  (mcolOK d i).inter (mrowOK d i)

theorem colOK_indep (x : E n) (y : E p) :
    ColOK d i s (spikeDraw d.a d.K i s x y) ↔
    ColOK d i s (spikeDraw d.a d.K i s x 0) := by
  simp only [ColOK,spike_v,spike_colNoise]

theorem fail_and {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P Q : Ω → Prop}
    {a b : ℝ≥0∞} (h : μ {x | ¬P x} ≤ a) (h' : μ {x | ¬Q x} ≤ b) :
    μ {x | ¬(P x ∧ Q x)} ≤ a+b := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add h h'))
  intro x hx
  exact not_and_or.mp hx

theorem col_fail (hs : Ready i s) (hi : i < d.m) (h : Active d i s) :
    stdGaussian (E n) {x | ¬ ColOK d i s (spikeDraw d.a d.K i s x 0)} ≤
      7*ex (failPower d) := by
  let F := compK d.K i s
  have hF : Sym (compK d.K i s) := squeeze_sym d.symm _ _
  have h₁ (u : E n) (hu : ‖F u‖ ≤ d.L) :
      stdGaussian (E n) {x | ¬ |⟪u,colNoise d.a d.K i s (spikeDraw d.a d.K i s x 0)⟫|
        ≤ d.ξ*d.r} ≤ 2*ex (failPower d) := by
    simp only [spike_colNoise,← sym_inner hF,not_le]
    exact (measure_mono (fun x hh => (show d.ξ*d.r < |⟪F u,gnoise x⟫| from hh).le)).trans (scalar_tail d d.self_aspect d.npos hu)
  have h₂ : stdGaussian (E n) {x |
      ¬ ‖d.K (colNoise d.a d.K i s (spikeDraw d.a d.K i s x 0))‖ ≤ d.L} ≤ ex (failPower d) := by
    have ht := (hs.1.squeeze_fourth d.symm).2.trans d.fourth
    have ho : ‖F‖ ≤ ‖d.K‖ := hs.1.squeeze_op _
    refine (measure_mono ?_).trans (large_norm_tail d (U := d.K*F)
      (d.norm_product le_rfl ho) ht)
    intro x hx
    simp only [Set.mem_ofPred_eq,spike_colNoise,not_le] at hx
    exact hx.le
  unfold ColOK
  refine le_trans (fail_and (a := 2*ex (failPower d)) ?_
    (fail_and (h₁ d.a.s (h.fs hs)) (fail_and (h₁ (d.K d.a.s) (h.fks hs)) h₂))) (by ring_nf; exact le_rfl)
  simp only [spike_v,not_le]
  exact column_norm_tail d hi hs h

theorem row_fail (hs : Ready i s) (hi : i < d.m) (x : E n) :
    stdGaussian (E p) {y | ¬ RowOK d i s (spikeDraw d.a d.K i s x y)} ≤
      4*ex (failPower d) := by
  unfold RowOK
  refine (fail_and (a := 2*ex (failPower d)) (b := 2*ex (failPower d)) ?_ ?_).trans
    (by ring_nf; exact le_rfl)
  · simp only [spike_rowNoise,rightP,← cut_symm,not_le]
    have ht : ‖cut (i+1) (Q s) d.a.t‖ ≤ d.L := (hs.2.contract _).trans (d.unit.le.trans d.Lone)
    exact (measure_mono (fun y hy =>
      (show d.ξ*d.r < |⟪cut (i+1) (Q s) d.a.t,gnoise y⟫| from hy).le)).trans
        (scalar_tail d d.aspect d.ppos ht)
  · simp only [spike_b,hit,spike_w_column]
    by_cases hu : |⟪d.a.s,W (column d.K d.a.mat i s x) i⟫| ≤ 4*d.G*d.r
    · simp only [hu,true_implies,not_le]
      exact row_norm_tail d hi hs hu
    · simp [hu]

end GraphClustering.Probe
end
