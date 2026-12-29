module

public import ProbeEnergy

/-! Lemma 26(iii). The unstopped null bound only uses the upper second trace. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


theorem ratio_le {L : ℝ} (hL : 1 ≤ L) (hn : 0 < n) (hp : 0 < p) (h : (n:ℝ) ≤ L*p) :
    ratio n p ≤ L := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [ratio,← Real.sqrt_inv,inv_div]
  exact Real.sqrt_le_iff.mpr ⟨by linarith,(div_le_iff₀ hp').mpr
    (h.trans (mul_le_mul_of_nonneg_right (by nlinarith) hp'.le))⟩

theorem second_upper {H : Op n} {ω r : ℝ} (hn : 0 < n)
    (h : |tr (H^2)/n - 1| ≤ ω*r) (hw : ω*r ≤ 1) :
    tr (H^2) ≤ 2*n := by
  have hh : tr (H^2)/n ≤ 2 := by linarith [(abs_le.mp h).2]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp hh

theorem small_clipped {K : Op n} {r D L : ℝ} (hK : ‖K‖ ≤ (√r/D)⁻¹) (hr : 0 < r)
    (hr' : r ≤ 1) (hL : 0 < L) (hD : 0 < D) (h : r*D*L ≤ 1/4) :
    r^2 * ‖K‖ * L ≤ 1/4 := by
  have hl : r ≤ √r := by nlinarith [Real.sqrt_nonneg r, Real.sq_sqrt hr.le]
  have he : ‖K‖ ≤ D/r := by
    rw [inv_div] at hK
    exact hK.trans (by gcongr)
  calc
    _ ≤ r^2 * (D/r) * L := by gcongr
    _ = r * D * L := by field_simp
    _ ≤ _ := h

theorem compressed_form {K : Op n} (hK : Sym K) (ht : tr (K^2) ≤ 2*n)
    {r L : ℝ} (hL : 0 < L) (hop : r^2 * ‖K‖ * L ≤ 1/4)
    {s : Hist n p} (hs : Ready i s) :
    Sym (compK K i s) ∧ tr ((compK K i s)^2) ≤ 2*n ∧
      r^2 * ‖compK K i s‖ * L ≤ 1/4 :=
  ⟨squeeze_sym hK i _,(hs.1.squeeze_tr hK).1.trans ht,
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hs.1.squeeze_op K) (sq_nonneg r)) hL.le) hop⟩

/-- (95), valid for every deterministic block with indices below both
dimensions. No bounds on a signal or on the fourth trace are needed. -/
theorem lemma26_null {H : Op n} (hH : Sym H) {L D r u : ℝ} (hL : 1 ≤ L)
    (hD : 0 < D) (hn : 0 < n) (hp : 0 < p) (hγ : (n:ℝ) ≤ L*p)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : r*D*L ≤ 1/4) (hu : 0 < u)
    (ht : tr (H^2) ≤ 2*n) (e : Start p) {m : ℕ} (hm : m ≤ n) (hm' : m ≤ p)
    {J : Finset ℕ} (hJ : J ⊆ range m) :
    sample n e {z | u*J.card*r^2 ≤ |statistic (clip r D H) J z.1 z.2|} ≤
      2 * ex (-energyRate L u*n*J.card*r^4) := by
  let K := clip r D H
  let d : Trial n p := ⟨K,0,e⟩
  have hc := clip_bounds hH hr hD
  have hL' := zero_lt_one.trans_le hL
  have hop := small_clipped hc.op hr hr' hL' hD hs
  have he : ∀ i ∈ J, EnergyForm d (score K) r L i := by
    intro i _ s h
    obtain ⟨a,b,c⟩ := compressed_form hc.symm (hc.second.trans ht) hL' hop h
    exact Or.inr ⟨_,0,a,by simp,b,c,score_null K i s⟩
  have h := energy_tail d (score_measurable K) hm hm' hJ hL' hu hr (ratio_le hL hn hp hγ) he
  simpa only [d, Trial.law, Trial.value, Trial.state,add_zero,statistic] using h

end GraphClustering.Probe
end
