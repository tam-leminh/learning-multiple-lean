module

public import LocalLLNBase
public import LocalDisjoint
public import LocalOverlap
public import LocalLoading
public import LocalMarginal

/-! Laws of large numbers for one prescribed line, including an isolated
vertex. Counts and endpoint signals differ only in the mark on the line. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset GraphClustering.Degree GraphClustering.PairTest
open scoped Topology Classical

namespace GraphClustering.LocalLaw

variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {e : Triple ℓ}
    {b : Fin ℓ → Measure ℝ}

private theorem pair_bound {a : Atom} {C : ℝ}
    (M P W : Place a n → Place a n → ℝ)
    (hd : ∀ f u, ¬ SharesVertex f u → M f u = P f u)
    (hu : ∀ f u, |M f u| ≤ 4 * W f u)
    (hO : (∑ f, ∑ u, if SharesVertex f u then W f u else 0) ≤ C * n) :
    (∑ f, ∑ u, M f u) ≤
      (∑ f, ∑ u, if SharesVertex f u then 0 else P f u) + 4 * C * n := by
  have h := mul_le_mul_of_nonneg_left hO (by norm_num : (0 : ℝ) ≤ 4)
  rw [← mul_assoc] at h
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  by_cases hs : SharesVertex f u
  · rw [ite_eq_left hs, ite_eq_left hs, zero_add]
    exact (le_abs_self _).trans (hu f u)
  · rw [ite_eq_right hs, ite_eq_right hs, mul_zero, add_zero, hd f u hs]

variable [NeZero ℓ] [∀ i, IsProbabilityMeasure (b i)]

private theorem limit_aux
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hk : KernelLimit η e.2.2) (a : Atom) (signal : Bool) :
    Converges (fun n => vertexLaw n η e.2.2 b)
      (fun n v => (∑ f : Place a n, term signal a f v) / n)
      (∑ x, limitMass η e.2.2 (line a.1) a.2 x * (if signal then endpoint e a.1 x else 1)) := by
  let F := fun x => if signal then endpoint e a.1 x else 1
  refine converges_of_occurrences (ι := Place a)
    (C := 4 * overlapConst a.1 a.1 (2*R^2/δ))
    (fun _ => term signal a) (single_limit hk a F) (disjoint_limit hk a F) ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*R^2/δ))]
    with n hn hN
  refine ⟨vertexLaw_prob hδ hη ht hN, term_integrable hδ hη ht hb hN signal a,
    term_mul_integrable hδ hη ht hb hN signal a,
    sum_congr rfl (fun f _ => term_integral hδ hη ht hb hN signal a f), ?_⟩
  exact pair_bound (a := a) _ _ _
    (fun f u hu => term_mul_integral hδ hη ht hb hN signal a f u hu)
    (term_mul_bound hδ hη ht hb hN signal a) (overlap_bound a.1 a.1 hδ hη ht hn hN)

/-- The count of placements divided by the number of vertices converges
in probability to the mass of this prescribed degree pattern. -/
theorem countStat_limit (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hk : KernelLimit η e.2.2) (a : Atom) :
    Converges (fun n => vertexLaw n η e.2.2 b)
      (fun _ v => countStat a v.1.2.1) (atomMass η e.2.2 a) := by
  simpa [countStat, atomMass, term] using limit_aux hδ hη ht hb hk a false

/-- The statistic marked by signed square roots at both endpoints converges
in probability to its population signal. -/
theorem signalStat_limit (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (hk : KernelLimit η e.2.2) (a : Atom) :
    Converges (fun n => vertexLaw n η e.2.2 b)
      (fun _ v => signalStat a v) (atomSignal η e a) := by
  simpa [signalStat, atomSignal, term] using limit_aux hδ hη ht hb hk a true

theorem countStat_converges (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (a : Atom) :
    Converges (fun n => vertexLaw n η e.2.2 b)
      (fun _ v => countStat a v.1.2.1) (atomMass η e.2.2 a) :=
  countStat_limit hδ hη ht hb (kernel_limit hδ hη ht) a

theorem signalStat_converges (hδ : 0 < δ) (hη : InBox δ R η) (ht : |e.2.2| ≤ 1)
    (hb : Moments η e b) (a : Atom) :
    Converges (fun n => vertexLaw n η e.2.2 b)
      (fun _ v => signalStat a v) (atomSignal η e a) :=
  signalStat_limit hδ hη ht hb (kernel_limit hδ hη ht) a

end GraphClustering.LocalLaw
end
