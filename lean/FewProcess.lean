module

public import FewScores

/-! Measurable families of the experiments in Proposition 29. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {Θ Ω G X : Type} [MeasurableSpace Θ] [MeasurableSpace Ω]
variable [MeasurableSpace G] [MeasurableSpace X] {P : Θ → Experiment G X n p}
variable {B : ℝ} {t : Probe.Design b B} {κ : ℕ → ℝ}
variable {θ : Ω → Θ} {g : Ω → Fin m → G} {v : Ω → Fin m → X} {Y : Ω → ArrayData m n p}


structure Process (P : Θ → Experiment G X n p) : Prop where
  source : Measurable fun x => (P x).source
  prob : ∀ x, IsProbabilityMeasure (P x).source
  gate : ∀ o : G, MeasurableSet {u : Θ × X | (o,u.2) ∈ (P u.1).gate}
  laws : ∀ o : G, Measurable fun x => (P x).model.μ o
  initial : ∀ o : G, Measurable fun u : Θ × X => (P u.1).model.a o u.2
  signal : Measurable fun u : Θ × X => (P u.1).model.M u.2
  direction : Measurable fun u : Θ × X => (P u.1).model.w u.2
  matrix : ∀ o : G, Measurable fun x => (P x).H o

theorem Process.msamples (h : Process P) (m : ℕ) :
    Measurable fun x => sampling (P x) m := by
  let _ := h.prob
  have hi : Measurable fun x => iid m (P x).source :=
    mseries (μ := fun _ : Fin m => fun x => (P x).source) (fun _ => h.source)
  exact mproduct hi (measurable_const (a := standard m n p))

theorem Process.mmeans (h : Process P) (hθ : Measurable θ) (hv : Measurable v) :
    Measurable fun u => means (P (θ u)).model (v u) :=
  Measurable.of_eval fun i => h.signal.comp (hθ.prodMk ((measurable_pi_apply i).comp hv))

theorem Process.mview (h : Process P) (m : ℕ) :
    Measurable fun z : Θ × Draw G X m n p => observe (P z.1) z.2 :=
  (mctx.comp measurable_snd.fst).prodMk
    (measurable_snd.snd.add (h.mmeans measurable_fst (mlat.comp measurable_snd.fst)))

theorem Process.mpass (h : Process P) (hθ : Measurable θ) (hv : Measurable v)
    (hY : Measurable Y) (g : Fin m → G) :
    MeasurableSet {u | Pass t (testScale A n) (P (θ u)).model (P (θ u)).H
      (last l n) κ g (v u) (Y u)} := by
  have ha : Measurable fun u => (P (θ u)).H ∘ g :=
    Measurable.of_eval fun i => (h.matrix (g i)).comp hθ
  have hw : Measurable fun u => (P (θ u)).model.w ∘ v u :=
    Measurable.of_eval fun i => h.direction.comp (hθ.prodMk ((measurable_pi_apply i).comp hv))
  simp only [Pass,Set.ofPred_and]
  refine (mclear_joint ha hw hY).inter ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (mscore_joint ha hY j) measurable_const

theorem Process.mterm (h : Process P) (hθ : Measurable θ) (hv : Measurable v) (hY : Measurable Y)
    (g : Fin m → G) : Measurable fun u => Replicate.term (P (θ u)).model
      ((P (θ u)).cut t l A κ) g (Y u) (v u) := by
  have hw : Measurable fun u => weight (P (θ u)).model g (v u) :=
    measurable_fun_prod _ fun i _ =>
      (h.initial (g i)).comp (hθ.prodMk ((measurable_pi_apply i).comp hv))
  have hm (i : Fin m) : Measurable fun u => likelihood ((P (θ u)).model.M (v u i)) (Y u i) :=
    mlike (h.signal.comp (hθ.prodMk ((measurable_pi_apply i).comp hv)))
      ((measurable_pi_apply i).comp hY)
  have hc := h.mpass (t := t) (l := l) (A := A) (κ := κ) hθ hv (hY.sub (h.mmeans hθ hv)) g
  exact hw.mul ((measurable_fun_prod _ fun i _ => hm i).mul (measurable_one.indicator hc))

theorem Process.mfixed (h : Process P) (g : Fin m → G) :
    Measurable fun u : Θ × ArrayData m n p =>
      (P u.1).likelihood t l A κ (g,u.2) := by
  let μ := fun u : Θ × ArrayData m n p => draws (P u.1).model.μ g
  have hu : Measurable μ :=
    mseries (μ := fun i => fun u : Θ × ArrayData m n p => (P u.1).model.μ (g i))
      (fun i => (h.laws (g i)).comp measurable_fst)
  exact mintegral hu (h.mterm (t := t) (l := l) (A := A) (κ := κ)
    measurable_fst.fst measurable_snd measurable_fst.snd g)

theorem mcount [Fintype G] [MeasurableSingletonClass G]
    {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (F : Θ → G × U → V) (h : ∀ g, Measurable fun p : Θ × U => F p.1 (g,p.2)) :
    Measurable fun u : Θ × G × U => F u.1 u.2 := by
  have hh : Measurable fun u : G × Θ × U => F u.2.1 (u.1,u.2.2) :=
    measurable_from_prod_countable_right h
  exact hh.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem Process.mfull [Fintype G] [MeasurableSingletonClass G] (h : Process P)
    (m : ℕ) (t : Design b B) (l A : ℝ) (κ : ℕ → ℝ) :
    Measurable fun u : Θ × View G m n p => (P u.1).likelihood t l A κ u.2 :=
  mcount (fun x : Θ => (P x).likelihood t l A κ (m := m))
    (fun g => h.mfixed (t := t) (l := l) (A := A) (κ := κ) g)

end GraphClustering.Few
end
