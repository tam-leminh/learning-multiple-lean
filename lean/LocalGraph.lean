module

public import LocalGraphAssembly
public import LocalLLN

/-! Common-degree testing at the boundary. Fixed weighted path matrices
concentrate at their limiting signal. Their normalized squared trace has
the one-sided bound needed for the variance calculation. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset GraphClustering.Degree
namespace GraphClustering.LocalLaw

variable {ℓ : ℕ} [NeZero ℓ] {δ R : ℝ} {η : Param ℓ} {e : Triple ℓ}
  {b : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (b i)]

theorem localMatrix_signal_converges (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (s : Finset Atom) (w : Atom → ℝ) (ν : ℝ) :
    Converges (fun n => PairTest.vertexLaw n η e.2.2 b)
      (fun _ v => ν * Path.form (localMatrix s w v.1.2.1) (PairTest.loadingVector v))
      (ν * ∑ a ∈ s, w a * atomSignal η e a) :=
  localMatrix_signal_of_atoms hδ hη ht hb s w ν (signalStat_converges hδ hη ht hb)

theorem localMatrix_trace_upper (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (s : Finset Atom) (w : Atom → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (PairTest.vertexLaw n η e.2.2 b).real
      {v | (∑ a ∈ s, w a ^ 2 * atomMass η e.2.2 a) + ε <
        Path.Z (localMatrix s w v.1.2.1)}) atTop (𝓝 0) :=
  localMatrix_trace_of_atoms hδ hη ht s w (countStat_converges hδ hη ht hb) hε

end GraphClustering.LocalLaw
end
