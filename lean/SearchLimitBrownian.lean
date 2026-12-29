module

public import SearchLimitIncrements
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! A continuous version of the projective Gaussian law via dyadic approximation. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
variable {s t : ℝ≥0} {n M : ℕ}
variable {f : ℝ≥0 → ℝ}


def smooth (f : ℝ≥0 → ℝ) (t : ℝ≥0) := limUnder atTop (fun n => f (snap n t))

def remainder (n : ℕ) := ∑' k, allowance (k + n)

theorem uniform_tail (h : ∀ k ≥ n, Good f M k) (ht : t < M) :
    dist (f (snap n t)) (smooth f t) ≤ remainder n := by
  let a k := f (snap k t)
  have hs := (summable_nat_add_iff n).mpr allowance_sum
  have hb (k : ℕ) : dist (a (k + n)) (a (k.succ + n)) ≤ allowance (k + n) := by
    rw [Nat.succ_add]
    exact h (k+n) (by omega) t t ht ht (by rw [dist_self]; exact step_pos _)
  have hc := cauchySeq_of_dist_le_of_summable (f := fun k => a (k+n)) _ hb hs
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have hx' := (tendsto_add_atTop_iff_nat (f := a) n).mp hx
  have he := dist_le_tsum_of_dist_le_of_tendsto₀ _ hb hs hx
  change dist (a n) (limUnder atTop a) ≤ _
  rw [hx'.limUnder_eq]
  simpa only [Nat.zero_add, remainder] using he

theorem smooth_continuous (h : ∀ M : ℕ, ∀ᶠ n in atTop, Good f M n) : Continuous (smooth f) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨M,hM⟩ := exists_nat_gt t
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (h M)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hr : Tendsto remainder atTop (𝓝 0) := tendsto_sum_nat_add allowance
  have hs := ((hr.add allowance_sum.tendsto_atTop_zero).add
    (hr.comp (tendsto_add_atTop_nat 1)))
  rw [zero_add,zero_add] at hs
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop n₀).and (hs.eventually_lt_const hε)).exists
  have hmt : (t : ℝ) < M := by exact_mod_cast hM
  refine ⟨min (step n) ((M : ℝ) - t), lt_min (step_pos n) (sub_pos.mpr hmt), ?_⟩
  intro s hst
  obtain ⟨hs,ht⟩ := lt_min_iff.mp hst
  have hsm : s < M := by
    rw [NNReal.dist_eq,abs_lt] at ht
    exact_mod_cast (show (s : ℝ) < M by linarith [ht.2])
  have h₁ := uniform_tail (n := n) (fun k hk => hn₀ k (by omega)) hsm
  have h₂ := uniform_tail (n := n+1) (fun k hk => hn₀ k (by omega)) hM
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_le_add (add_le_add h₁ (hn₀ n hn s t hsm hM hs)) h₂).trans_lt hl)

theorem smooth_brownian (h : IsPreBrownianReal X P) :
    IsBrownianReal (fun t ω => smooth (X · ω) t) P where
  toIsPreBrownianReal := h.congr fun t =>
    (ae_snap h t).mono fun _ ht => ht.limUnder_eq.symm
  cont := (ae_good h).mono fun _ hω => smooth_continuous hω

open ProbabilityTheory.BrownianReal

def law : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit (α := fun _ => ℝ) projectiveFamily isProjectiveMeasureFamily_projectiveFamily

instance law_probability : IsProbabilityMeasure law := by
  unfold law
  infer_instance

theorem pre_brownian : IsPreBrownianReal (fun t ω => ω t) law where
  hasLaw I := ⟨I.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

def W (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : ℝ := smooth ω t

theorem brownian : IsBrownianReal W law := smooth_brownian pre_brownian

end GraphClustering.SearchLimit
end
