module

public import ReflectionPeak

/-! Detection and overshoot at the first strict crossing of a sampled path. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}
variable {f : ℝ≥0 → ℝ}


def First (f : ℝ≥0 → ℝ) (T : ℝ≥0) (b : ℝ) (n k : ℕ) : Prop :=
  b < f (node T n k) ∧ ∀ j < k, f (node T n j) ≤ b

def Cross (f : ℝ≥0 → ℝ) (T : ℝ≥0) (b : ℝ) (n : ℕ) : Prop :=
  ∃ k ≤ n, First f T b n k

def Higher (f : ℝ≥0 → ℝ) (T : ℝ≥0) (b : ℝ) (n : ℕ) : Prop :=
  ∃ k ≤ n, First f T b n k ∧ f (node T n k) < f T

theorem First.unique (h : First f T b n k) (h' : First f T b n j) : k = j := by
  apply le_antisymm
  · exact le_of_not_gt (fun hlt => (h.2 j hlt).not_gt h'.1)
  · exact le_of_not_gt (fun hlt => (h'.2 k hlt).not_gt h.1)

theorem crossed (hk : k ≤ n) (h : b < f (node T n k)) : Cross f T b n := by
  have hex : ∃ i, b < f (node T n i) := ⟨k,h⟩
  exact ⟨Nat.find hex,(Nat.find_min' hex h).trans hk,Nat.find_spec hex,
    fun _ hj => le_of_not_gt (Nat.find_min hex hj)⟩

theorem detect (hT : 0 < T) (hf : ContinuousOn f (Set.Icc 0 T)) :
    ∀ᶠ n in atTop, Cross f T b n ↔ b < maximum f 0 T := by
  by_cases h : b < maximum f 0 T
  · obtain ⟨t,ht,ht'⟩ := (maximum_spec hT.le hf).1
    obtain ⟨k,hk,htk⟩ := mesh_approx hT ht.2
    have hh := (hf t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨htk,Eventually.of_forall fun n => ⟨bot_le,(node_lt hT (hk n)).le⟩⟩)
    rw [ht'] at hh
    filter_upwards [hh.eventually_const_lt h] with n hn
    exact iff_of_true (crossed (hk n) hn) h
  refine Eventually.of_forall fun n => iff_of_false ?_ h
  rintro ⟨k,hk,hb⟩
  exact h (hb.1.trans_le (point_le hf (node_lt hT hk).le))

theorem higher_limit (hT : 0 < T) (hf : ContinuousOn f (Set.Icc 0 T)) (hz : f 0 ≤ b) :
    ∀ᶠ n in atTop, Higher f T b n ↔ b < f T := by
  by_cases h : b < f T
  · have hp := h.trans_le (point_le hf le_rfl)
    filter_upwards [detect hT hf (b := b), steps_small hT hf (sub_pos.mpr h)] with n hn hs
    obtain ⟨k,hk,hb⟩ := hn.mpr hp
    refine iff_of_true ⟨k,hk,hb,?_⟩ h
    have hk' : 0 < k := by
      by_contra! hh
      have h0 := hb.1
      rw [Nat.eq_zero_of_le_zero hh] at h0
      simp [node] at h0
      exact hz.not_gt h0
    linarith [hs k hk' hk,hb.2 (k-1) (by omega)]
  refine Eventually.of_forall fun n => iff_of_false ?_ h
  rintro ⟨k,_,hb,hl⟩
  exact h (hb.1.trans hl)

end GraphClustering.Reflection
end
