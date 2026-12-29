module

public import LikelihoodSignal

/-! A positive fraction of the loadings reach the threshold for sign prediction. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Topology ENNReal Classical
namespace GraphClustering.Recovery

open LocalLaw Empirical Degree

variable {n ℓ : ℕ}

def Many (z : Likelihood.Loads n) : Prop :=
  (∀ i, z i ∈ Set.Icc (0:ℝ) 2) ∧
    (n:ℝ)/4 ≤ (Finset.univ.filter fun i => (1:ℝ)/2 ≤ z i).card

theorem measurable_many : MeasurableSet {z : Likelihood.Loads n | Many z} := by
  have hc : Measurable (fun z : Likelihood.Loads n =>
      ∑ i, if (1:ℝ)/2 ≤ z i then (1:ℝ) else 0) := by
    refine Finset.measurable_sum univ fun i _ => ?_
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hc
  simp only [Many, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter (fun i => measurable_pi_apply i measurableSet_Icc)).inter
    (measurableSet_le measurable_const hc)

private def loadTest (ℓ : ℕ) : Test ℓ where
  val _ t := t
  cont _ := continuous_id
  bound _ _ ht := by rw [abs_of_nonneg ht.1]; exact ht.2.trans (by norm_num)

private theorem load_sum (P : Population ℓ) :
    HasSum ((loadTest ℓ).rate P) 1 := by
  have hh := hasSum_sum (s := univ) (fun u : Label ℓ => fun _ =>
    (phi_hasSum (P.η.2 u.1)).mul_left (labelWeight P.η u * (loadTest ℓ).avg P u))
  simp only [mul_one] at hh
  have he : ∑ u, labelWeight P.η u * (loadTest ℓ).avg P u = 1 := by
    rw [Fintype.sum_prod_type, ← P.mean_b]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_bool, labelWeight, LocalLaw.Population.η, Test.avg, loadTest]
    ring
  rw [he] at hh
  exact hh

private theorem many_of_close (P : Population ℓ) {v : PairTest.Vertex n ℓ}
    (hs : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) {r : ℝ} (hr : r ≤ (n:ℝ)/8)
    (hc : (loadTest ℓ).close P r v) : Many v.2 := by
  have ha := close_abs (show Pressure.Close (deg v) v.2 ((loadTest ℓ).rate P) r from hc)
    (f := fun _ => 1) (fun k => by rw [abs_one]; exact (Pressure.scale_ge k).1)
    (a := 1) (by simpa only [mul_one] using load_sum P)
  have hb : ∑ i, v.2 i ≤ ∑ i, ((1:ℝ)/2 + if (1:ℝ)/2 ≤ v.2 i then 3/2 else 0) := by
    refine sum_le_sum fun i _ => ?_
    split <;> linarith [(hs i).2]
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin] at hb
  simp only [mul_one] at ha
  exact ⟨hs, by linarith only [hb, (abs_le.mp ha).1, hr]⟩

theorem many_loads [NeZero ℓ] (P : Population ℓ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (Empirical.law P n).real {v | ¬ Many v.2} ≤ ε := by
  intro ε hε
  obtain ⟨δ,B,hδ,hη,_⟩ := P.common_box P
  let R := max 1 (max B (2 * B^2 / P.D))
  have hR : 1 ≤ R := le_max_left _ _
  have hB : B ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hD : 2 * B^2 ≤ R * mean P.η := by
    rw [P.mean_eq]
    exact (div_le_iff₀ P.degree_pos).mp ((le_max_right _ _).trans (le_max_right _ _))
  let K := cost R / ε
  have hK : 0 < K := div_pos (cost_pos hR) hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12*R)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((8*K)^2))] with n hn hn'
  have hh : Regime P n R := ⟨Empirical.valid hδ hη P.interaction.le hR hB hD, hn⟩
  have hc : K * √(n:ℝ) ≤ n/8 := by
    have ha : 8*K ≤ √(n:ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr hn'
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (n:ℝ))]
  have hb := (loadTest ℓ).close_bound hh hK
  rw [show cost R / K = ε by unfold K; exact div_div_cancel₀ (cost_pos hR).ne'] at hb
  have hm : Empirical.law P n {v | ¬ Many v.2} ≤ ENNReal.ofReal ε := by
    refine le_trans (measure_mono_ae ?_) hb
    filter_upwards [PairTest.vertexLaw_support P.η P.τ P.support] with v hv
    exact fun hbad hclose => hbad (many_of_close P hv hc hclose)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hε.le)

end GraphClustering.Recovery
end
