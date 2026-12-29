module

public import ReplicateTail
public import CycleSearchHorizon

/-! Common deterministic hypotheses for Lemma 22 and Corollary 27 on the retained draws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle GraphClustering.Cycle.Multi
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {j J M : ℕ} {H : Op n} {a : Spike n p}
variable {C C₀ K T b κ ω r : ℝ}

structure WeightOK (H : Op n) : Prop where
  symm : Sym H
  trace : tr (H^2) = n

structure Regular (b : ℝ) (H : Op n) (a : Spike n p) : Prop extends WeightOK H where
  unit : ‖a.t‖ = 1
  amp : b⁻¹ ≤ a.α ∧ a.α ≤ b
  size : ‖a.s‖ + ‖H a.s‖ + ‖(H^2) a.s‖ + tr (H^4)/n ≤ b

theorem WeightOK.fourth (h : WeightOK H) : 0 ≤ tr (H^4)/n := by
  have he : Sym (H^2) := h.symm.pow 2
  have ht := tr_square_nonneg he
  rw [← pow_mul] at ht
  exact div_nonneg ht (Nat.cast_nonneg _)

theorem WeightOK.second (h : WeightOK H) (hn : 0 < n) (hω : 0 ≤ ω) (hr : 0 ≤ r) :
    |tr (H^2)/n-1| ≤ ω*r := by
  rw [h.trace,div_self (by positivity),sub_self,abs_zero]
  exact mul_nonneg hω hr

theorem Regular.inputs (h : Regular b H a) (hs : Side n p b) (hω : 0 ≤ ω) (hr : 0 ≤ r)
    (hh : |a.rate H-1| ≤ 1) : Inputs a H b ω r := by
  refine ⟨hs,h.unit,h.amp,h.symm,?_,h.toWeightOK.second hs.hn hω hr,?_⟩
  · linarith only [h.size,norm_nonneg (H a.s)]
  · rw [abs_le] at hh
    exact ⟨by linarith,by linarith⟩

theorem Regular.alpha (h : Regular b H a) (hb : 0 < b) : 0 ≤ a.α :=
  (inv_nonneg.mpr hb.le).trans h.amp.1

theorem Regular.hyp (h : Regular b H a) (hb : 1 ≤ b) (hn : 0 < n)
    (hc : b^2 ≤ C) (hl : 1 ≤ log n)
    (hr : |a.rate H| ≤ 1+C*log n*(n:ℝ)^(-1/3:ℝ)) (M j : ℕ) :
    Diag.Hyp M C (log n) (coord h.symm a (throughOrder (4^j))) := by
  have h1 : 0 < b := zero_lt_one.trans_le hb
  have h2 : b ≤ C := by nlinarith
  have h3 := h.toWeightOK.fourth
  have h4 := norm_nonneg a.s
  have h5 := norm_nonneg (H a.s)
  have h6 := norm_nonneg ((H^2) a.s)
  have h7 := h.size
  constructor
  · simpa only [coord,Fintype.card_fin,trace_entries_pow] using h.trace
  · simp only [coord,Fintype.card_fin,trace_entries_pow]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (by linarith)
  · exact (pow_le_pow_left₀ (h.alpha h1) h.amp.2 2).trans hc
  · simp only [coord,norm_dot]
    linarith
  · simp only [coord,norm_dot,h.unit]
    exact hb.trans h2
  · simp only [coord,entries_apply,norm_dot]
    exact le_trans (by linarith : ‖H a.s‖ ≤ C)
      (le_mul_of_one_le_right (h1.le.trans h2) hl)
  · rw [coord_level _ h.unit,Fintype.card_fin]
    exact hr
  · intro k _
    simp only [coord,throughOrder]
    split <;> simp <;> linarith

theorem aspect (hs : Side n p b) (hc : b ≤ C) : Diag.Aspect (Fin n) (Fin p) C := by
  constructor <;> rw [Fintype.card_fin,Fintype.card_fin]
  · exact hs.aspect.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  · exact hs.reverse.trans (mul_le_mul_of_nonneg_right hc (by positivity))

def ScoreReady (m n : ℕ) (b C C₀ : ℝ) :=
  ∀ p, Side n p b → ∀ (A : Fin m → Op n) (a : Fin m → Spike n p),
    (∀ i, Regular b (A i) (a i)) →
    (∀ i, |(a i).rate (A i)| ≤ 1+C*log n*(n:ℝ)^(-1/3:ℝ)) →
    ∀ j, 1 ≤ j → j ≤ searchHorizon n →
    (∀ i, (4:ℝ)^j * |(a i).rate (A i)-1| ≤ 2) →
    ∀ κ, cycleTime m j + |κ| ≤ C₀ * log n →
    standard m n p {Z | score A j (Z + fun i => data (a i)) ≤ κ} ≤
      ENNReal.ofReal (tailConst m 2) * ex (-cycleTime m j/2 + κ)

theorem score_ready (hb : 1 ≤ b) (hc : b^2 ≤ C) (hm : (m:ℝ) ≤ C) (hc₀ : 0 < C₀) :
    ∀ᶠ n : ℕ in atTop, ScoreReady m n b C C₀ := by
  have hbc : b ≤ C := by nlinarith
  have h1 := hb.trans hbc
  filter_upwards [lemma22_uniform (M := fun n => 4^searchHorizon n)
      (L := fun n => log n) h1 hc₀ searchError_decay,
    tendsto_natCast_atTop_atTop.eventually
      (tendsto_log_atTop.eventually (eventually_ge_atTop 1))] with n he hl
  intro p hs A a h hr j hj hj' hd κ hk
  let _ : NeZero n := ⟨hs.hn.ne'⟩
  let _ : NeZero p := ⟨hs.hp.ne'⟩
  have hl' (i : Fin m) : -1 ≤ (a i).rate (A i) := by
    have hh := (le_mul_of_one_le_left (abs_nonneg ((a i).rate (A i)-1))
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := j))).trans (hd i)
    linarith only [(abs_le.mp hh).1]
  have ht := he hl (coordinates (fun i => (h i).symm) a j) id (aspect hs hbc)
    (fun i => (h i).hyp hb hs.hn hc hl (hr i) _ j)
  exact barrier_tail (fun i => (h i).symm) (fun i => (h i).unit)
    (fun i => (h i).alpha (zero_lt_one.trans_le hb)) (fun i => (h i).trace) hl' hd
    (Nat.pow_le_pow_right (by decide) hj') (by norm_num) h1 hm hk ht


end GraphClustering.Replicate
end
