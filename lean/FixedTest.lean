module

public import FixedSeparation
public import FixedGood
public import PairNetwork
public import LocalMatrixSparse
public import LocalSelect
public import LocalGraph

/-! A fixed finite test with an arbitrarily small prescribed pair of error probabilities. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open GraphClustering.Degree
open scoped Topology Classical

namespace GraphClustering.LocalLaw

open GraphClustering.Cycle GraphClustering.PairTest

variable {ℓ n : ℕ}

def fixedExperiment (p m : ℕ) (μ : Measure (Vertex n ℓ)) [IsProbabilityMeasure μ]
    (s : Finset Atom) (w : Atom → ℝ) (ν A Z ε : ℝ) :
    Law (Observation n p ℓ) (Info n p ℓ) (Entries n p) where
  info := μ.prod (noise (Fin p))
  noise := noise (Fin n × Fin p)
  prob_info := by unfold noise; infer_instance
  prob_noise := by unfold noise; infer_instance
  observe := observeNetwork ν
  measurable_observe := measurable_observeNetwork ν
  good := fixedGood (testM m) n p s w ν A Z ε
  measurable_good := fixedGood_measurable _ _ _ _ _ _ _ _ _

variable {p : ℕ → ℕ} {m D : ℕ} {r r₀ ν ε ξ : ℝ}

def Aspect (p : ℕ → ℕ) (D : ℕ) : Prop :=
  ∀ᶠ n in atTop, n ≤ D * p n ∧ p n ≤ D * n

theorem Aspect.real (hp : Aspect p D) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ (D:ℝ) * p n ∧ (p n:ℝ) ≤ (D:ℝ) * n := by
  filter_upwards [hp] with n hn
  exact_mod_cast hn

variable [NeZero ℓ] {η : Param ℓ} {e : Triple ℓ}
    {b : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (b i)] {δ R : ℝ}

theorem fixed_error (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hν : 0 ≤ ν) (hp : Aspect p D) (hs : Separation m r ε)
    (hξ : 0 < ξ) (htime : 18 * 2 / testTime m ≤ ξ / 2)
    (s : Finset Atom) (w : Atom → ℝ) (hr : |r₀| ≤ 1)
    (ha : |atomMean η e ν s w - r₀| < ε) (hz : atomSquare η e.2.2 s w ≤ 1)
    (E : ∀ n, Set (Observation n (p n) ℓ)) (hE : ∀ n, MeasurableSet (E n))
    (herr : ∀ n, ∀ o ∈ E n, ∀ t : ℝ, |t-r₀| ≤ 5 * ε →
      testTime m / 3 ≤ |(fixedRule n (p n) ℓ m s w).score o - scoreMean m t|) :
    ∀ᶠ n in atTop, (network n (p n) η e.2.2 ν b).real (E n) ≤ ξ := by
  let A := atomMean η e ν s w
  let Z := atomSquare η e.2.2 s w
  have hfail := fixedGood_failure hδ hη ht hb (testM m) s w ν A Z ε hs.pos hp.real
    (localMatrix_signal_converges hδ hη ht hb s w ν)
    (localMatrix_trace_upper hδ hη ht hb s w hs.pos)
  obtain ⟨L,hL,hsp⟩ := localMatrix_sparse s w
  have hvar := fixed_conditional_variance (ℓ:=ℓ) (testM m) (L+D) (by omega) hν ε
  filter_upwards [hvar, hfail.eventually (ge_mem_nhds (half_pos hξ)), hp,
    eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (2*R^2/δ))] with n hvar' hsmall hd hn hsize
  have hp' : 0 < p n := Nat.pos_of_ne_zero fun h => by
    have h1 := hd.1
    simp [h] at h1
    omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin (p n)) := ⟨⟨0,hp'⟩⟩
  have : IsProbabilityMeasure (vertexLaw n η e.2.2 b) := vertexLaw_prob hδ hη ht hsize
  let P := fixedExperiment (p n) m (vertexLaw n η e.2.2 b) s w ν A Z ε
  let U := fixedRule n (p n) ℓ m s w
  change P.observed.real (E n) ≤ ξ
  have htotal : P.failure + 18 * 2 / testTime m ≤ ξ :=
    (add_le_add hsmall htime).trans_eq (add_halves ξ)
  apply le_trans (P.error_bound U hs.time (by norm_num : (0:ℝ) ≤ 2) (hE n) ?_) htotal
  rintro ⟨v,u⟩ ⟨hu,hb',hx,hz',hw⟩
  let H := localMatrix s w v.1.2.1
  let Y := shift (cycleScale (Fin n) (Fin (p n))) ν (loadingVector v) (unitDirection u)
  have hid : P.score U (v,u) = fun z => cycleScore m H (noiseMatrix z + Y) := rfl
  rw [hid]
  refine ⟨cycleScore_memLp m H Y, ?_, ?_⟩
  · obtain ⟨hw',hrow⟩ := hsp v.1.2.1 hu
    have hsym := localMatrix_symm s w v.1.2.1
    have hv := hvar' _ hp' (hd.1.trans (Nat.mul_le_mul_right _ (by omega)))
      (hd.2.trans (Nat.mul_le_mul_right _ (by omega))) H hsym
      (fun i => (hrow i).trans (by omega))
      (fun i j => (hw' i j).trans (Nat.cast_le.mpr (by omega))) v hb' u hw
    simp only [cycleScore_eq_weightedScore]
    refine hv.trans ?_
    have hm := hs.variance (Path.Z H) (Path.Z_nonneg hsym)
      (hz'.trans (add_le_add_left hz _))
    linarith only [hm]
  · intro z hbad
    have he := herr n _ hbad _ (conditional_signal_close hs.small hr ha hx hw)
    rw [← cycleScore_mean m H hν (loadingVector v) (unitDirection u)] at he
    exact he


end GraphClustering.LocalLaw
end
