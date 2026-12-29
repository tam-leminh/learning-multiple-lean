module

public import ProbeRegime

/-! Signal and noise readouts are measurable from consecutive projected histories. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (d : Regime n p)

variable {Ω : Type} [MeasurableSpace Ω] {s z : Ω → Hist n p}

theorem malign (a : Spike n p) (hs : Measurable s) (i : ℕ) :
    Measurable (fun x => align a i (s x)) :=
  minner (measurable_const (a := a.t)) (hs.snd.fst.eval (a := i))

theorem mspent (a : Spike n p) (hs : Measurable s) (i : ℕ) :
    Measurable (fun x => spent a i (s x)) :=
  Finset.measurable_sum _ fun k _ => (malign a hs k).pow_const 2

theorem mgain (a : Spike n p) (K : Op n) (hs : Measurable s) (i : ℕ) :
    Measurable (fun x => gain a K i (s x)) :=
  (measurable_const (a := a.α^2)).mul (minner measurable_const
    (mapply (mcompK (measurable_const (a := K)) hs i) (measurable_const (a := a.s))))

theorem mdrift (a : Spike n p) (K : Op n) (hs : Measurable s) (i : ℕ) :
    Measurable (fun x => drift a K i (s x)) :=
  ((malign a hs i).pow_const 2).mul (mgain a K hs i)

theorem mleft (hs : Measurable s) (i : ℕ) : Measurable (fun x => leftP i (s x)) := mcut hs.fst i

theorem mright (hs : Measurable s) (i : ℕ) : Measurable (fun x => rightP i (s x)) :=
  mcut hs.snd.fst (i+1)

theorem mraw (K : Op n) (hs : Measurable s) (hz : Measurable z) (i : ℕ) :
    Measurable (fun x => raw K i (s x) (z x)) :=
  mapply (mleft hs i) (K.continuous.measurable.comp (hz.snd.snd.fst.eval (a := i)))

theorem mcolNoise (a : Spike n p) (K : Op n) (hs : Measurable s) (hz : Measurable z)
    (i : ℕ) : Measurable (fun x => colNoise a K i (s x) (z x)) :=
  (mraw K hs hz i).sub (((measurable_const (a := a.left)).mul (malign a hs i)).smul
    (mapply (mcompK (measurable_const (a := K)) hs i) (measurable_const (a := a.s))))

theorem mrowNoise (a : Spike n p) (hs : Measurable s) (hz : Measurable z)
    (i : ℕ) : Measurable (fun x => rowNoise a i (s x) (z x)) :=
  (hz.snd.snd.snd.eval (a := i)).sub (((measurable_const (a := a.right)).mul
    (minner (measurable_const (a := a.s)) (hz.fst.eval (a := i)))).smul
    (mapply (mright hs i) (measurable_const (a := a.t))))

theorem mcross (a : Spike n p) (K : Op n) (hs : Measurable s) (hz : Measurable z)
    (i : ℕ) : Measurable (fun x => cross a K i (s x) (z x)) :=
  minner ((measurable_const (a := a.s)).sub (mapply (mleft hs i) (measurable_const (a := a.s))))
    (K.continuous.measurable.comp (mcolNoise a K hs hz i))

theorem mabs {f : Ω → ℝ} (hf : Measurable f) : Measurable (fun z => |f z|) := by
  simpa only [Real.norm_eq_abs] using hf.norm

theorem mbelow (hs : Measurable s) (i : ℕ) : MeasurableSet {x | Below d i (s x)} :=
  (measurableSet_le (mabs (malign d.a hs i)) measurable_const).inter
    (measurableSet_le (mspent d.a hs i) measurable_const)

theorem mactive (hs : Measurable s) (i : ℕ) : MeasurableSet {x | Active d i (s x)} := by
  have he (u : Hist n p) : Active d i u ↔ Below d i u ∧
      ‖d.K (leftP i u d.a.s)‖ ≤ d.L ∧ ‖d.K (leftP i u (d.K d.a.s))‖ ≤ d.L ∧
      |gain d.a d.K i u - d.σ| ≤ d.ε*d.r :=
    ⟨fun h => ⟨h.primary,h.first,h.next,h.close⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  simp only [he]
  exact (mbelow d hs i).inter
    ((measurableSet_le (d.K.continuous.measurable.comp
      (mapply (mleft hs i) measurable_const)).norm measurable_const).inter
    ((measurableSet_le (d.K.continuous.measurable.comp
      (mapply (mleft hs i) measurable_const)).norm measurable_const).inter
    (measurableSet_le (mabs ((mgain d.a d.K hs i).sub (measurable_const (a := d.σ)))) measurable_const)))

end GraphClustering.Probe
end
