module

public import EarlyRare
public import CycleScaleVerified

/-! A near profile and the true residual share one Gaussian array at each score scale. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit GraphClustering.Cycle GraphClustering.Probe GraphClustering.Cycle.ScaleData
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}
variable {H F : Fin m → Op n} {w : Fin m → Spike n p}


def reading (H : Fin m → Op n) (w : Fin m → Spike n p) (j : ℕ)
    (z : ScaleData.Sample m n p) :=
  score H j (bundle z + fun i => data (w i))

def noiseReading (H : Fin m → Op n) (p j : ℕ) (z : ScaleData.Sample m n p) :=
  score H j (bundle z)

theorem near_match (hb : 1 ≤ b) (hc : b^2 ≤ C) (hs : Side n p b)
    (hl : 1 ≤ log n) (h : ∀ i, Regular b (H i) (w i))
    (hg : ∀ i, Few.Controlled b (F i))
    (hr : ∀ i, |(w i).rate (H i)| ≤ 1+C*log n*(n:ℝ)^(-1/3:ℝ))
    (hx : ∀ i, |(w i).rate (H i)-1| ≤ ((4:ℝ)^j)⁻¹)
    (hy : ∀ i, |Path.innerTrace (entries (H i)) (entries (F i))-1| ≤ ((4:ℝ)^j)⁻¹) :
    MatchHyp C 0 m n p j j (reading H w j) (noiseReading F p j) true := by
  let D : Fin m → ScaleData n p := fun i =>
    ⟨entries (H i),entries (F i),(w i).s.ofLp,(w i).t.ofLp,(w i).α^2,sq_nonneg _,
      symm_entries (h i).symm,symm_entries (hg i).1.symm,
      (trace_entries_pow _ _).trans (h i).trace,
      (trace_entries_pow _ _).trans (hg i).1.trace⟩
  have hbc : b ≤ C := by nlinarith
  refine ⟨D,1,1,((4:ℝ)^j)⁻¹,?_,rfl,?_,?_,by simp,?_,?_,?_⟩
  · funext z
    unfold reading Replicate.score ScaleData.candidate
    apply sum_congr rfl
    intro i _
    have ht := coord_offset (h i).symm (w i) ((h i).alpha (by linarith)) (fun _ => 1)
    change Cycle.shift _ _ _ _ = _ at ht
    change weightedScore _ _ _ (noiseMatrix (bundle z i + data (w i)).ofLp) = _
    rw [noise_add,← ht]
    rfl
  · intro i
    refine ⟨?_,by simpa only [D] using hy i⟩
    change |(Replicate.coord (h i).symm (w i) (fun _ => 1)).level-1*1| ≤ _
    rw [coord_level _ (h i).unit,one_mul]
    exact hx i
  · refine ⟨le_rfl,zero_le_one,le_rfl,by positivity,?_,by simp,?_⟩
    · rw [one_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    · simp
  · simp
  · constructor <;> simp only [Fintype.card_fin]
    · exact hs.aspect.trans (by gcongr)
    · exact hs.reverse.trans (by gcongr)
  · rintro ⟨i,_|_⟩
    · exact noise_hyp (fun i => (hg i).1) hs.hn (hb.trans hbc)
        (fun i => (hg i).2.trans hbc) p (4^j) j i
    · have ht := (h i).hyp hb hs.hn hc hl (hr i) (4^j) j
      refine ⟨ht.tr2,ht.tr4,ht.nu,ht.x,ht.u,ht.hx,ht.level,?_⟩
      intro k _
      change |(1:ℝ)| ≤ C
      rw [abs_one]
      exact hb.trans hbc

def Comparison (m n p : ℕ) (C l ξ : ℝ) : Prop :=
  ∀ (J : ℕ → Fin m → Op n) (F : Fin m → Op n) (w : Fin m → Spike n p),
    (∀ j ∈ Icc 1 (last l n), MatchHyp C 0 m n p j j
      (reading (J j) w j) (noiseReading F p j) true) →
    (standard m n p) (searchTooLow m (last l n) (clock l n)
      (fun j Z => score (J j) j (Z + fun i => data (w i))) (score F)) ≤ ENNReal.ofReal ξ

theorem comparison_ready (hm : m = 2*d) (hc : 1 ≤ C)
    (hl : Tendsto levels atTop (𝓝 1)) (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ p, 0 < p → Comparison m n p C (levels n) ξ := by
  have ht := clock_inf hl
  have hu : ∀ᶠ n in atTop, clock (levels n) n ≤ log n := by
    filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 1)] with n hn hv
    linarith [clock_bound hn (levels n)]
  filter_upwards [critical_comparison_hyp hm hc (le_refl (0:ℝ)) (le_refl (0:ℝ)) ht hu hξ,
    ht.eventually (eventually_ge_atTop 1),hu,eventually_gt_atTop 0] with n ha hv hL hn
  intro p hp J F w hh
  let _ : NeZero p := ⟨hp.ne'⟩
  let R := last (levels n) n
  let U := fun j => reading (J j) w j
  let N := noiseReading F p
  have hs : shellScale R ≤ clock (levels n) n := last_scale hv
  have hx := ha (fun _ _ => (∅ : Finset Unit)) (fun _ _ _ => 0) U N (le_refl R)
    (last_search hn hv) hs (hs.trans hL) (by simp) (by simp) hh
  let S := searchTooLow m R (clock (levels n) n)
    (fun j Z => score (J j) j (Z + fun i => data (w i))) (score F)
  have hS : MeasurableSet S := by
    unfold S searchTooLow
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases hj : j ∈ Icc 1 R
    case neg => simp [hj]
    simp only [hj,true_and]
    exact measurableSet_lt ((((mscore (J j) j).comp (measurable_id.add measurable_const)).sub
      measurable_const).sub measurable_const) ((mscore F j).sub measurable_const)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hξ.le]
  change (standard m n p).real S ≤ _
  rw [← (bundle_law m n p).measureReal_preimage hS.nullMeasurableSet]
  exact (measureReal_mono Set.subset_union_right (measure_ne_top _ _)).trans hx.le

end GraphClustering.Early
end
