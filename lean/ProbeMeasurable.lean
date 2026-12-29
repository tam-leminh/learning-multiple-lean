module

public import ProbeHistory

/-! Joint measurability of both query steps, including the weight and shift matrices. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {Ω : Type} [MeasurableSpace Ω]

theorem mupdate {a : Ω → ℕ → E n} (ha : Measurable a) {x : Ω → E n} (hx : Measurable x)
    (i : ℕ) : Measurable (fun ω => Function.update (a ω) i (x ω)) := by
  apply Measurable.of_eval
  intro k
  by_cases h : k = i
  · subst k; simpa using hx
  · simp only [Function.update_of_ne h]
    exact ha.eval

theorem mapply {K : Ω → Rect n p} {x : Ω → E p} (hK : Measurable K) (hx : Measurable x) :
    Measurable (fun ω => K ω (x ω)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hK.prodMk hx)

theorem mcomp {m : ℕ} {K : Ω → Rect n p} {L : Ω → Rect p m} (hK : Measurable K)
    (hL : Measurable L) : Measurable (fun ω => (K ω).comp (L ω)) :=
  (continuous_fst.clm_comp continuous_snd).measurable.comp (hK.prodMk hL)

theorem mcut {w : Ω → ℕ → E n} (hw : Measurable w) (i : ℕ) :
    Measurable (fun ω => cut i (w ω)) :=
  (cut_continuous (I := Fin n) i).measurable.comp hw

theorem mcolumn {K : Ω → Op n} {X : Ω → Rect n p} {s : Ω → Hist n p}
    {g : Ω → E n} (hK : Measurable K) (hX : Measurable X) (hs : Measurable s)
    (hg : Measurable g) (i : ℕ) :
    Measurable (fun ω => column (K ω) (X ω) i (s ω) (g ω)) := by
  have ha : Measurable (fun ω => act i (s ω) (g ω + X ω (Q (s ω) i))) :=
    mapply (mcut hs.fst i) ((measurable_const (a := (√n)⁻¹)).smul
      (hg.add (mapply hX (hs.snd.fst.eval (a := i)))))
  have hv := mapply (mcut hs.fst i) (mapply hK ha)
  have hw := (normalize_measurable (n := n) i).comp (hs.fst.prodMk hv)
  exact (mupdate hs.fst hw i).prodMk
    (hs.snd.fst.prodMk ((mupdate hs.snd.snd.fst ha i).prodMk hs.snd.snd.snd))

theorem mrow {X : Ω → Rect n p} {s : Ω → Hist n p} {f : Ω → E p}
    (hX : Measurable X) (hs : Measurable s) (hf : Measurable f) (i : ℕ) :
    Measurable (fun ω => row (X ω) i (s ω) (f ω)) := by
  have hb : Measurable (fun ω => respond i (s ω) (f ω + adjoint (X ω) (W (s ω) i))) :=
    mapply (mcut hs.snd.fst (i+1)) ((measurable_const (a := (√p)⁻¹)).smul
      (hf.add (mapply (adjoint.continuous.measurable.comp hX) (hs.fst.eval (a := i)))))
  have hq := (normalize_measurable (n := p) (i+1)).comp (hs.snd.fst.prodMk hb)
  exact hs.fst.prodMk ((mupdate hs.snd.fst hq (i+1)).prodMk
    (hs.snd.snd.fst.prodMk (mupdate hs.snd.snd.snd hb i)))

end GraphClustering.Probe
end
