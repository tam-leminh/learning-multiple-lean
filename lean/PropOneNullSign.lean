module

public import PropOneNullPair

/-! From a restricted sign-pair moment to the mean overlap of any randomized estimator. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


private def useOutput (A : Estimator n p) (s : Spins n) : Obs n p ℓ → ℝ≥0∞ :=
  Likelihood.extend (fun g _ Y => reward A s (g,Y))

private theorem useOutput_meas (A : Estimator n p) (s : Spins n) :
    Measurable (useOutput (ℓ := ℓ) A s) :=
  mextend fun _ _ => (reward_meas A s).comp (measurable_const.prodMk measurable_id)

private def labelPay (A : Estimator n p) (s : Spins n) : Extra n p ℓ :=
  further (labelCase s) (fun g _ Y => reward A s (g,Y))

private theorem good_labelPay (A : Estimator n p) (s : Spins n) :
    Good (labelPay (ℓ := ℓ) A s) :=
  fun g a => (good_label s g a).mul
    ((reward_meas A s).comp (measurable_const.prodMk measurable_snd))

private theorem payoff_parts (P : Population ℓ) (A : Estimator n p) [IsMarkovKernel A]
    (U : Set (Vertex n ℓ)) (H : ℝ) (v : E p × Vertex n ℓ) :
    payoff P A v ≤ (∑ s, trueTest P U H (labelPay A s) v) +
      (event U H p)ᶜ.indicator 1 v := by
  by_cases hv : v ∈ event U H p
  · rw [Set.indicator_of_notMem (show v ∉ (event U H p)ᶜ from not_not.mpr hv),add_zero]
    refine le_trans ?_ (single_le_sum (f := fun s => trueTest P U H (labelPay A s) v)
      (fun _ _ => zero_le) (mem_univ (marks v.2.1.1)))
    simp only [trueTest,hv,ite_true,labelPay,further,labelCase,one_mul]
    exact le_rfl
  · rw [Set.indicator_of_mem (show v ∈ (event U H p)ᶜ from hv)]
    exact (payoff_le P A v).trans le_add_self

private theorem prob_reject [NeZero ℓ] {h : Range P δ T} {C : ℝ}
    (he : 0 < ε) (he' : ε < 1) (hg : Guarantee h Set.univ U ε C p) :
    drawLaw P n p (event U (radius ε) p)ᶜ ≤ ENNReal.ofReal ε := by
  let := hg.prob
  rw [measure_compl hg.event_meas (measure_ne_top _ _),measure_univ,tsub_le_iff_right]
  exact le_trans (by rw [← ENNReal.ofReal_add he.le (sub_nonneg.mpr he'.le),
    add_sub_cancel,ENNReal.ofReal_one]) (add_le_add le_rfl hg.retained)

private theorem sign_gram (hn : 0 < n) (he : 0 < ε)
    (P : Population ℓ) (A : Estimator n p) [IsMarkovKernel A]
    (U : Set (Vertex n ℓ)) (H : ℝ) (q : Obs n p ℓ) :
    ∑ s, signL P U H q s * useOutput A s q ≤
      ENNReal.ofReal ε * Likelihood.extend (L P U H 1) q + ENNReal.ofReal ε +
        ENNReal.ofReal ε⁻¹ * tailMass (signL P U H q) (ε^2) := by
  obtain ⟨_ | ⟨g,a⟩,Y⟩ := q
  · simp [useOutput,Likelihood.extend]
  · exact (gram_reward hn he (signL P U H (some (g,a),Y)) A (g,Y)).trans
      (add_le_add (add_le_add (mul_le_mul_right (signL_total P U H (some (g,a),Y)) _)
        le_rfl) le_rfl)

private theorem pay_bound [NeZero ℓ] {h : Range P δ T} {C : ℝ}
    (hn : 0 < n) (he : 0 < ε) (hg : Guarantee h Set.univ U ε C p)
    (A : Estimator n p) [IsMarkovKernel A] :
    ∑ s, ∫⁻ v, trueTest P U (radius ε) (labelPay A s) v ∂drawLaw P n p ≤
      ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε⁻¹ *
        ∫⁻ q, tailMass (signL P U (radius ε) q) (ε^2) ∂base P n p := by
  let := hg.prob
  let F (s : Spins n) (q : Obs n p ℓ) := signL P U (radius ε) q s * useOutput A s q
  have hU := hg.restricted.measurable
  have hm : Measurable (Likelihood.extend (L P U (radius ε) (p := p) 1)) :=
    mextend (mL P hU _ good_one)
  refine le_trans (b := ∑ s, ∫⁻ q, F s q ∂base P n p) ?_ ?_
  · exact (sum_congr rfl fun s _ => (hg.obs _ (good_label s) _ (useOutput_meas A s)).symm).le
  refine (move_integral F).trans ((lintegral_mono (sign_gram hn he P A U (radius ε))).trans ?_)
  have hmul : Measurable (fun q => ENNReal.ofReal ε *
      Likelihood.extend (L P U (radius ε) (p := p) 1) q) := measurable_const.mul hm
  have hadd : Measurable (fun q => ENNReal.ofReal ε *
      Likelihood.extend (L P U (radius ε) (p := p) 1) q + ENNReal.ofReal ε) :=
    hmul.add measurable_const
  rw [lintegral_add_left hadd,lintegral_add_left hmul,lintegral_const_mul _ hm,
    lintegral_const_mul _ (tail_meas P hU _ _),hg.mass,lintegral_const,measure_univ,mul_one]
  exact add_le_add (add_le_add (mul_le_of_le_one_right zero_le prob_le_one) le_rfl) le_rfl

theorem overlap_bound [NeZero ℓ] {h : Range P δ T} {C r : ℝ}
    (hn : 0 < n) (hp : 1 < p) (he : 0 < ε) (he' : ε < 1)
    (hg : Guarantee h Set.univ U ε C p) (hc : Comparison P P U U (radius ε) C r p)
    (ht : (∫⁻ y, angleDensity P P U U (radius ε) (bad (p := p) (ε^2)) y) ≤
      ENNReal.ofReal (ε^2))
    (A : Estimator n p) [IsMarkovKernel A] : meanOverlap P A ≤ 4*ε := by
  have ht' := (tail_int hg.restricted.measurable hp hc (ε^2)).trans ht
  have hm (s : Spins n) := mtrueTest P hg.restricted.measurable (radius ε)
    (good_labelPay A s)
  have hu : (∫⁻ v, payoff P A v ∂drawLaw P n p) ≤ ENNReal.ofReal (4*ε) := by
    refine (lintegral_mono (payoff_parts P A U (radius ε))).trans ?_
    rw [lintegral_add_left (Finset.measurable_fun_sum _ fun s _ => hm s),
      lintegral_finsetSum _ (fun s _ => hm s),lintegral_indicator_one hg.event_meas.compl]
    refine (add_le_add ((pay_bound hn he hg A).trans
      (add_le_add le_rfl (mul_le_mul_right ht' _))) (prob_reject he he' hg)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ε⁻¹),sq,inv_mul_cancel_left₀ he.ne',
      ← ENNReal.ofReal_add he.le he.le,← ENNReal.ofReal_add (by positivity) he.le,
      ← ENNReal.ofReal_add (by positivity) he.le]
    congr 1
    ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end GraphClustering.Recovery
end
