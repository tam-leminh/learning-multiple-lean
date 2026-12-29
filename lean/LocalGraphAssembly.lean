module

public import LocalGraphOverlap
public import LocalOverlap

/-! From the laws of individual path counts and endpoint products to a
fixed finite path matrix. The trace bound is one-sided. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset GraphClustering.Degree
namespace GraphClustering.LocalLaw

variable {ℓ : ℕ} [NeZero ℓ] {δ R : ℝ} {η : Param ℓ} {e : Triple ℓ}
  {b : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (b i)]

theorem different_paths_negligible {τ : ℝ} (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (j k : ℕ) :
    Converges (fun n => PairTest.vertexLaw n η τ b)
      (fun n v => parallelCount j k v.1.2.1 / n) 0 := by
  refine parallelCount_converges j k hδ hη ht (C := overlapConst j k (2*R^2/δ)) ?_
  intro n hn hN
  rw [parallelCount_avg]
  exact different_bound j k hδ hη ht hn hN

theorem localMatrix_signal_of_atoms (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (s : Finset Atom) (w : Atom → ℝ) (ν : ℝ)
    (hS : ∀ a, Converges (fun n => PairTest.vertexLaw n η e.2.2 b)
      (fun _ v => signalStat a v) (atomSignal η e a)) :
    Converges (fun n => PairTest.vertexLaw n η e.2.2 b)
      (fun _ v => ν * Path.form (localMatrix s w v.1.2.1) (PairTest.loadingVector v))
      (ν * ∑ a ∈ s, w a * atomSignal η e a) := by
  have hμ := vertexLaw_eventually_prob (b := b) hδ hη ht
  have h := converges_weighted_sum s w _ _ hS hμ
  refine (h.const_mul ν hμ).of_ae fun n => ?_
  filter_upwards [PairTest.vertexLaw_support (n := n) η e.2.2 hb.1] with v hv
  exact localMatrix_signal s w ν v (fun i => (hv i).1)

theorem localMatrix_trace_of_atoms (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (s : Finset Atom) (w : Atom → ℝ)
    (hC : ∀ a, Converges (fun n => PairTest.vertexLaw n η e.2.2 b)
      (fun _ v => countStat a v.1.2.1) (atomMass η e.2.2 a))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (PairTest.vertexLaw n η e.2.2 b).real
      {v | (∑ a ∈ s, w a ^ 2 * atomMass η e.2.2 a) + ε <
        Path.Z (localMatrix s w v.1.2.1)}) atTop (𝓝 0) := by
  have hμ := vertexLaw_eventually_prob (b := b) hδ hη ht
  have hc := converges_weighted_sum s (fun a => w a ^ 2) _ _ hC hμ
  have hrow (a : Atom) := converges_weighted_sum s (fun c => |w a * w c|)
    _ (fun _ => 0) (fun c => different_paths_negligible hδ hη ht a.1 c.1) hμ
  have h := hc.add (converges_weighted_sum s (fun _ => 1) _ _ hrow hμ) hμ
  simp only [one_mul, mul_zero, sum_const_zero, add_zero] at h
  refine h.upper hμ ?_ hε
  intro n v
  simpa only [parallelCount, div_mul_eq_mul_div, mul_div_assoc] using
    localMatrix_trace s w v.1.2.1

end GraphClustering.LocalLaw
end
