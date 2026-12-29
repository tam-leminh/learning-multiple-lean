module

public import EarlyWindow

/-! From a conditional observable score test to the joint event on which Lemma 8 applies. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}
variable [Fintype G] [MeasurableSingletonClass G]


def win (E : Experiment G X n p) (m : ℕ) (l α a : ℝ) : Set (Draw G X m n p) :=
  {w | w.2 ∈ ahead (lowerSplit α (clock l n)) (last l n)
    (a * sigma m (clock l n)) (score (E.H ∘ ctx w.1))}

def Detects (E : Experiment G X n p) (l α η K ξ : ℝ) (U : ℕ → Set (View G m n p)) : Prop :=
  ∀ v ∈ initialSet E.gate m, ∃ Bad : Set (ArrayData m n p), standard m n p Bad ≤ ENNReal.ofReal ξ ∧
    ∀ Z ∉ Bad, ∀ i ∈ bins η K, ∀ j ∈ Icc 1 (lowerSplit α (clock l n)),
      left η i * sigma m (clock l n) ≤ score (E.H ∘ ctx v) j Z → Few.observe E (v,Z) ∈ U i

def Typical (E : Experiment G X n p) (m : ℕ) (l α η K ξ : ℝ) : Prop :=
  ∀ v ∈ initialSet E.gate m,
    standard m n p (outside (lowerSplit α (clock l n)) (sigma m (clock l n)) η K
      (score (E.H ∘ ctx v))) ≤ ENNReal.ofReal ξ

theorem win_meas (E : Experiment G X n p) (m : ℕ) (l α a : ℝ) :
    MeasurableSet (win E m l α a) := by
  have hm : Measurable fun w : Draw G X m n p => E.H ∘ ctx w.1 :=
    (measurable_of_countable (fun g : Fin m → G => E.H ∘ g)).comp (mctx.comp measurable_fst)
  have hx : Measurable fun w : Draw G X m n p => fun i => score (E.H ∘ ctx w.1) i w.2 :=
    Measurable.of_eval fun i => mscore_joint hm measurable_snd i
  exact measurableSet_lt (((maximum_meas _ _).comp hx).add measurable_const)
    ((maximum_meas 0 (lowerSplit α (clock l n))).comp hx)

def captured (E : Experiment G X n p) (m : ℕ) (t : Probe.Design b (probeTolerance r))
    (l A α η K : ℝ) (U : ℕ → Set (View G m n p)) : Set (Draw G X m n p) :=
  ⋃ i ∈ bins η K, event E m t l A (cutoff m α (clock l n) (left η i) η K) ∩
    (Few.observe E ⁻¹' U i)

theorem captured_meas (h : E.Kept m t l A ξ) {U : ℕ → Set (View G m n p)}
    (hu : ∀ i ∈ bins η K, MeasurableSet (U i)) (α : ℝ) :
    MeasurableSet (captured E m t l A α η K U) :=
  MeasurableSet.biUnion (Set.to_countable _) fun i hi => (mevent h _).inter (mobserve (hu i hi))

theorem cover (h : E.Kept m t l A ξ) {U : ℕ → Set (View G m n p)}
    (hξ : 0 < ξ) (hη : 0 < η) (ha : 4*η ≤ a) (hs : 0 < sigma m (clock l n))
    (ht : testCost t m * ((n:ℝ)^2)⁻¹ ≤ ξ)
    (hu : ∀ i ∈ bins η K, MeasurableSet (U i))
    (hd : Detects E l α η K ξ U) (hp : Typical E m l α η K ξ) :
    Covers E (win E m l α a) t l A (bins η K)
      (fun i => cutoff m α (clock l n) (left η i) η K) U (ENNReal.ofReal (4*ξ)) := by
  let Bad := win E m l α a \ captured E m t l A α η K U
  have hB : MeasurableSet Bad := (win_meas E m l α a).diff (captured_meas h hu α)
  refine ⟨Bad,hB,?_,?_⟩
  · have := h.initial.prob
    have hm : MeasurableSet (initialSet E.gate m) :=
      MeasurableSet.univ_pi fun _ => h.initial.measurable
    have hv : sampling E m Badᶜᶜ ≤ ENNReal.ofReal (ξ + (ξ + (ξ+ξ))) := by
      refine add_exclusion hm hB.compl hξ.le (by positivity) h.retained ?_
      intro v hv
      obtain ⟨D,hD,hdetect⟩ := hd v hv
      rw [compl_compl,ENNReal.ofReal_add hξ.le (by positivity),ENNReal.ofReal_add hξ.le hξ.le]
      let T := clock l n
      let O := outside (lowerSplit α T) (sigma m T) η K (score (E.H ∘ ctx v) (p := p))
      refine le_trans (measure_mono (t := O ∪ (D ∪ E.failed t A v)) ?_)
        ((measure_union_le _ _).trans (add_le_add (hp v hv) ((measure_union_le _ _).trans
          (add_le_add hD ((h.tests v hv).2.trans (ENNReal.ofReal_le_ofReal ht))))))
      rintro Z ⟨hwin,hout⟩
      by_cases ho : Z ∈ O
      · exact Or.inl ho
      by_cases hz : Z ∈ D
      · exact Or.inr (Or.inl hz)
      right
      right
      intro hclear
      obtain ⟨i,hi,hh,j,hj,he⟩ := locate (last l n) α hη ha hs
        (fun j => score (E.H ∘ ctx v) j Z) (score_zero _ _) hwin (not_not.mp ho)
      exact hout (Set.mem_iUnion₂.mpr ⟨i,hi,⟨hv,hclear,hh⟩,hdetect Z hz i hi j hj he⟩)
    rwa [compl_compl,show ξ+(ξ+(ξ+ξ)) = 4*ξ by ring] at hv
  intro w hw hn
  obtain ⟨i,hi,h₁,h₂⟩ := Set.mem_iUnion₂.mp (not_not.mp (fun hh => hn ⟨hw,hh⟩))
  exact ⟨i,hi,h₁,h₂⟩

end GraphClustering.Early
end
