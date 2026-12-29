module

public import RowStatsEstimates
public import PathWalkFitCandidates

/-! Uniform bounds on the two population denominators and the second moments. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath GraphClustering.Empirical
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable [NeZero ℓ] {i : Fin n} {h : Regime P n R}


omit [NeZero ℓ] in
theorem range_degree (hη : InBox δ R P.η) : P.D ∈ Set.Icc δ R := by
  rw [← P.mean_eq]
  constructor
  · calc
      _ = ∑ i, P.π i * δ := by rw [← sum_mul,P.total,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hη.rate i) (P.positive i).le
  calc
    _ ≤ ∑ i, P.π i * R := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hη.rate_le i) (P.positive i).le
    _ = _ := by rw [← sum_mul,P.total,one_mul]

theorem range_nu (hP : P ∈ F.atLevel l) :
    P.ν ∈ Set.Icc (√l / √(16 + F.R * 16 / (1 - F.limit))) (√l / exp (-F.R)) := by
  have hB : P.B ≤ F.limit := P.graph_level.symm.trans_le (F.graph_bound hP.1 hP.2.1.2)
  obtain ⟨hs,hs',hu,he⟩ := Path.Basis.generating_calibration P F.positive (F.box _ hP.1)
    F.strong_lt (hP.2.1.2.trans (F.stop _ hP.1)) F.limit_lt hB hP.2.2.le
  rw [hP.2.2] at he
  exact ⟨(div_le_iff₀ (hs.trans_le hs')).mpr
    (he.symm.trans_le (mul_le_mul_of_nonneg_left hs' P.strength.le)),hu⟩

omit [NeZero ℓ] in
theorem range_gain (P : Population ℓ) (hb : 1 ≤ b) (hs : Probe.Side n p b) :
    gain P n p ∈ Set.Icc (P.ν / b) (P.ν * b) := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hn := hs.hn
  have hp := hs.hp
  have hn' : (0:ℝ) < n := by positivity
  have hp' : (0:ℝ) < p := by positivity
  have he : gain P n p = P.ν * (√p / √n) := by
    unfold gain coeff
    rw [sqrt_mul hn'.le]
    field_simp
    rw [sq_sqrt hp'.le,mul_comm]
  have hh : b ≤ b^2 := by nlinarith
  have h₁ : √n ≤ b*√p := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt hp'.le]
    exact ⟨by positivity,hs.aspect.trans (by gcongr)⟩
  have h₂ : √p ≤ b*√n := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt hn'.le]
    exact ⟨by positivity,hs.reverse.trans (by gcongr)⟩
  rw [he,div_eq_mul_one_div P.ν]
  exact ⟨mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ hb' (by positivity),one_mul,mul_comm]; exact h₁)
    P.strength.le,mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr h₂) P.strength.le⟩

omit [NeZero ℓ] in
theorem range_price (hs : Probe.Side n p b) (ha : 0 < a) (hA : gain P n p ∈ Set.Icc a M) :
    price P n p / n ≤ 2*b + 8*M + 12*M^2 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hs.hn
  have hM := (ha.trans_le hA.1).trans_le hA.2
  have hM' : 0 < gain P n p := ha.trans_le hA.1
  have hu := hA.2
  apply (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr
  unfold price
  rw [add_mul,add_mul,mul_assoc 2]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs.reverse (by norm_num))
    ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 8)).trans
      (le_mul_of_one_le_right (by positivity) hn))) (by gcongr)

theorem uniform_regime (F : Classes ℓ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop, ∀ P : Population ℓ, P.η ∈ F.support → Regime P n R := by
  let R := max 1 (max F.R (2 * F.R^2 / F.δ))
  have hR : 1 ≤ R := le_max_left _ _
  have hR' : F.R ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR'' : 2 * F.R^2 ≤ R * F.δ :=
    (div_le_iff₀ F.positive).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨R,hR,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12*R))] with n hn P hP
  have hη := F.box _ hP
  refine ⟨Empirical.valid F.positive hη P.interaction.le hR hR' ?_,hn⟩
  rw [P.mean_eq]
  exact hR''.trans (mul_le_mul_of_nonneg_left (range_degree hη).1 (zero_le_one.trans hR))

theorem denominators (F : Classes ℓ) (hl : 0 < l) (hb : 1 ≤ b) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧
      ∀ {n p : ℕ}, Probe.Side n p b → ∀ P ∈ F.atLevel l,
      gain P n p ∈ Set.Icc a M ∧ P.D ∈ Set.Icc a M := by
  have hb' := zero_lt_one.trans_le hb
  have hδ := F.positive
  obtain ⟨η,hη⟩ := F.nonempty
  have hR : 0 < F.R := (hδ.trans_le ((F.box η hη).rate 0)).trans_le ((F.box η hη).rate_le 0)
  have hL := sub_pos.mpr F.limit_lt
  refine ⟨min F.δ (√l / √(16 + F.R * 16 / (1 - F.limit)) / b),
    max F.R (√l / exp (-F.R) * b),by positivity,by positivity,?_⟩
  intro n p hs P hP
  have hG := range_gain P hb hs
  have hν := range_nu hP
  have hD := range_degree (F.box _ hP.1)
  exact ⟨⟨(min_le_right _ _).trans ((div_le_div_of_nonneg_right hν.1 hb'.le).trans hG.1),
    (hG.2.trans (mul_le_mul_of_nonneg_right hν.2 hb'.le)).trans (le_max_right _ _)⟩,
    (min_le_left _ _).trans hD.1,hD.2.trans (le_max_left _ _)⟩

end GraphClustering.RowStats
end
