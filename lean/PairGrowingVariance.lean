module

public import PairSignal
public import CycleDiagMoments
public import CycleDiagUniform

/-! Appendix E. At the growing cutoff of Proposition 3, the order-two
diagram estimate bounds the remainder of the normalized cycle score
uniformly in both dimensions and in the coordinate. -/

@[expose] public section
noncomputable section
namespace GraphClustering.PairTest

open Filter Topology GraphClustering.Cycle GraphClustering.Cycle.Diag

private theorem single_remainder {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {M : ℕ} {C L v : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (har : Aspect ι κ C) (A : Coordinate ι κ) (hA : Bounds M C L A)
    (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hs : constant C * 2^5 * cycleError M (Fintype.card ι) L ≤ 1/8)
    (hv : 1 ≤ v) (hvar : Coordinate.comparison M A A = v) :
    Coordinate.remainder M A A ≤ v := by
  have hv' : max 1 (Multi.comparisonVar M (fun _ : Unit => A) (fun _ => ())
      (fun _ => 1)) ≤ v := by
    simp [Multi.comparisonVar, replicateForm, hvar, hv]
  have hm := Estimate.moments (H := 2) (estimate hC) hC (constant_nonneg hC)
    (fun _ : Unit => A) (fun _ => ()) (fun _ => 1) hL har (fun _ => hA) ha
    (hs.trans (by norm_num)) (by simpa using hC) hv'
  have h₂ := (hm 1 (by decide) (by norm_num)).2
  simp only [Multi.signedSum, Nat.mul_one] at h₂
  rw [joint_score_second_moment] at h₂
  norm_num [replicateForm, hvar, Nat.doubleFactorial] at h₂
  have hh := mul_le_mul_of_nonneg_right hs (zero_le_one.trans hv)
  linarith only [h₂, hh]

theorem growing_variance {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ), 0 < p → Aspect (Fin n) (Fin p) C →
      ∀ A : Coordinate (Fin n) (Fin p), Hyp (testM n) C (Real.log n) A →
      (∀ k, A.c k = 1) →
      scoreRemainder (testM n) (fun _ => 1) A.H
        (shift (cycleScale (Fin n) (Fin p)) A.ν A.X A.U) A.level ≤
          1 * (testTime n + 1) := by
  have he : 1 ≤ Real.exp C := Real.one_le_exp (zero_le_one.trans hC)
  have ha : Tendsto (fun n : ℕ => cycleError (testM n) n (Real.log n))
      atTop (𝓝 0) := testM_decay 2
  have hs := ha.const_mul (constant (Real.exp C) * 2^5)
  rw [mul_zero] at hs
  filter_upwards [eventually_gt_atTop 0, testTime_tendsto.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    ha.eventually (ge_mem_nhds zero_lt_one),
    hs.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with n hn ht hl ha' hs'
  intro p hp har A hA hc
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let _ : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have htr : (A.H * A.H).trace = n := by
    simpa only [sq, Fintype.card_fin] using hA.tr2
  have hvar : Coordinate.comparison (testM n) A A = testTime n := by
    have hnn : (n : ℝ) ≠ 0 := by positivity
    simp only [Coordinate.comparison, comparisonCov, htr, hc, Fintype.card_fin,
      div_self hnn, one_pow, mul_one, testTime, cycleTime, Nat.cast_one, one_mul, testM]
  have ha'' : cycleError (testM n) (Fintype.card (Fin n)) (Real.log n) ≤ 1 := by
    rw [Fintype.card_fin]
    exact ha'
  have hr := single_remainder he hl har.exp A (hA.bounds hC hl ha'') ha''
    (by rw [Fintype.card_fin]; exact hs') ht hvar
  rw [one_mul]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  rw [← show A.c = fun _ => 1 from funext hc]
  exact hr

end GraphClustering.PairTest
end
