module

public import ReplicateTest

/-! Simultaneous tests over all retained directions and dyadic scales. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {b B R : ℝ} {t : Design b B} {A : Fin m → Op n} {w : Fin m → E p}
variable {j J : ℕ} {κ : ℕ → ℝ}

def Clear (t : Design b B) (R : ℝ) (A : Fin m → Op n) (w : Fin m → E p)
    (Z : ArrayData m n p) : Prop :=
  ∀ i : Fin m, ∀ k : Fin n, scale R k ≤ top t →
    ¬t.reject (scale R k) (A i) (direction (w i)) (matrix (Z i))

theorem clear_meas {Ω : Type} [MeasurableSpace Ω] {f : Ω → Fin m → E p}
    {Z : Ω → ArrayData m n p} (hf : Measurable f) (hZ : Measurable Z)
    (t : Design b B) (R : ℝ) (A : Fin m → Op n) :
    MeasurableSet {u | Clear t R A (f u) (Z u)} := by
  simp only [Clear,Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => ?_
  exact (t.observable measurable_const (mdir ((measurable_pi_apply i).comp hf))
    (matrix_continuous.measurable.comp ((measurable_pi_apply i).comp hZ)) (scale R k)).compl

theorem total_antitone (t : Design b B) (n : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    t.total n s ≤ t.total n r := by
  apply mul_le_mul_right
  apply ex_mono
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hr hs 3)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.rate_pos.le) (by positivity))

theorem clear_fail (ht : TestGuarantee t) (hs : Side n p b) (hA : ∀ i, WeightOK (A i))
    (hw : ∀ i, w i ≠ 0) (hr : (n:ℝ)^(-(1/3:ℝ)) ≤ R) :
    standard m n p {Z | ¬Clear t R A w Z} ≤ (m:ℝ≥0∞) * n * t.total n R := by
  let F (u : Fin m × Fin n) := {Z : ArrayData m n p | scale R u.2 ≤ top t ∧
    t.reject (scale R u.2) (A u.1) (direction (w u.1)) (matrix (Z u.1))}
  have hh : {Z | ¬Clear t R A w Z} ⊆ ⋃ u, F u := by
    intro Z hZ
    change ¬Clear t R A w Z at hZ
    unfold Clear at hZ
    push Not at hZ
    obtain ⟨i,k,hk,hi⟩ := hZ
    exact Set.mem_iUnion.mpr ⟨(i,k),hk,hi⟩
  refine (measure_mono hh).trans ((measure_iUnion_fintype_le _ F).trans ?_)
  have h0 := (show 0 ≤ (n:ℝ)^(-(1/3:ℝ)) by positivity).trans hr
  have hp (u : Fin m × Fin n) : standard m n p (F u) ≤ t.total n R := by
    by_cases h : scale R u.2 ≤ top t
    · have hd := scale_lower h0 u.2
      exact (measure_mono (show F u ⊆ {Z | t.reject (scale R u.2) (A u.1)
        (direction (w u.1)) (matrix (Z u.1))} from fun _ hZ => hZ.2)).trans
        ((null_at ht hs (hA u.1) (hw u.1) (hr.trans hd) (h.trans (min_le_left _ _)) u.1).trans
          (total_antitone t n h0 hd))
    · simp [F,h]
  simpa only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul] using (sum_le_sum (s := univ) fun u _ => hp u)

theorem clear_miss (ht : TestGuarantee t) (hs : Side n p b)
    (hr : (n:ℝ)^(-(1/3:ℝ)) ≤ R) (hn : 1 ≤ n*R) (hR : 0 < R)
    (i : Fin m) (hw : w i ≠ 0) {a : Fin m → Spike n p}
    (h : Regular b (A i) (a i)) (hB : 0 ≤ B)
    (hl : |(a i).rate (A i) - 1| ≤ 1) (hd : |(a i).rate (A i) - 1| ≤ B*R)
    {z : ℝ} (he : |⟪(a i).t,direction (w i)⟫| = z) (hz : R ≤ z) (hu : z ≤ top t) :
    standard m n p {Z | Clear t R A w (Z + fun j => data (a j))} ≤ t.total n (z/2) := by
  obtain ⟨k,hk,hk'⟩ := choose_scale hR hn hz hu
  have hrk := scale_lower hR.le k
  have ha : Probe.Angle (a i).t (direction (w i)) (scale R k) := by
    rw [Probe.Angle,he]
    exact ⟨hk,hk'.le⟩
  have hp := miss_at ht hs h hw (hr.trans hrk) (hk.trans (hu.trans (min_le_left _ _)))
    ha hl (hd.trans (mul_le_mul_of_nonneg_left hrk hB)) i
  refine le_trans ?_ (hp.trans (total_antitone t n (by linarith) (by linarith)))
  exact measure_mono fun Z hZ => hZ i k (hk.trans hu)


end GraphClustering.Replicate
end
