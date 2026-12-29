module

public import ProbeIteration
public import ProbeTrace
public import ProbeClipBounds

/-! The observable statistic and its representation in a fresh column. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


def ratio (n p : ℕ) := (√((p:ℝ)/n))⁻¹

def compK (K : Op n) (i : ℕ) (s : Hist n p) := squeeze K i (W s)

def score (K : Op n) : StepFn n p := fun i s z =>
  ratio n p * (⟪A z i,K (A z i)⟫ - tr (compK K i s) / n)

/-- The statistic in (91) uses every queried column in J without stopping. -/
def statistic (K : Op n) (J : Finset ℕ) (e : E p) (M : Rect n p) :=
  ∑ i ∈ J, score K i (run K M e i) (run K M e (i+1))

def gnoise (x : E n) := (√n)⁻¹ • x

def centered (T : Op n) (l x : E n) :=
  ⟪gnoise x,T (gnoise x)⟫ - tr T / n + ⟪l,gnoise x⟫

theorem minner {Ω : Type} [MeasurableSpace Ω] {x y : Ω → E n} (hx : Measurable x)
    (hy : Measurable y) : Measurable (fun z => ⟪x z,y z⟫) :=
  (continuous_fst.inner continuous_snd).measurable.comp (hx.prodMk hy)

theorem mcompK {Ω : Type} [MeasurableSpace Ω] {K : Ω → Op n} {s : Ω → Hist n p}
    (hK : Measurable K) (hs : Measurable s) (i : ℕ) :
    Measurable (fun z => compK (K z) i (s z)) :=
  mcomp (mcut hs.fst i) (mcomp hK (mcut hs.fst i))

theorem mscore {Ω : Type} [MeasurableSpace Ω] {K : Ω → Op n} {s z : Ω → Hist n p}
    (hK : Measurable K) (hs : Measurable s) (hz : Measurable z) (i : ℕ) :
    Measurable (fun ω => score (K ω) i (s ω) (z ω)) := by
  have ha := hz.snd.snd.fst.eval (a := i)
  have ht := (tr_continuous (I := Fin n)).measurable.comp (mcompK hK hs i)
  exact (measurable_const (a := ratio n p)).mul
    ((minner ha (mapply hK ha)).sub (ht.div_const (n:ℝ)))

theorem score_measurable (K : Op n) : StepMeasurable (score (p := p) K) :=
  fun i => mscore measurable_const measurable_fst measurable_snd i

theorem mstatistic {Ω : Type} [MeasurableSpace Ω] {K : Ω → Op n} {M : Ω → Rect n p}
    {e : Ω → E p} (hK : Measurable K) (he : Measurable e) (hM : Measurable M)
    (J : Finset ℕ) : Measurable (fun z => statistic (K z) J (e z) (M z)) :=
  Finset.measurable_sum _ fun i _ => mscore hK (mrun hK hM he i) (mrun hK hM he (i+1)) i

theorem draw_a (K : Op n) (X : Rect n p) (i : ℕ) (s : Hist n p) (x : E n) (y : E p) :
    A (draw K X i s x y) i = act i s (x + X (Q s i)) := by
  simp only [A,draw,row,column,Function.update_self]

theorem score_null (K : Op n) (i : ℕ) (s : Hist n p) (x : E n) (y : E p) :
    score K i s (draw K 0 i s x y) = ratio n p * centered (compK K i s) 0 x := by
  rw [score,draw_a,zero_apply,add_zero,centered,inner_zero_left,add_zero]
  simp only [act,leftP,compK,squeeze_eval,gnoise,cut_symm i (W s) _ (K _)]

end GraphClustering.Probe
end
