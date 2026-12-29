module

public import PathWalkTarget
public import Population

/-! Transport of the generating profile to a comparison law. Its mean
loading need not equal one. A temporary normalization lets us use the
Lipschitz bound on the enlarged admissible set. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open MeasureTheory Filter Real Degree LocalLaw

variable {ℓ : ℕ} {δ R t B : ℝ} {η θ : Param ℓ} {e : Triple ℓ}

private def loadMean (θ : Param ℓ) (e : Triple ℓ) := ∑ i, θ.1 i * e.1 i

private def adjusted (e : Triple ℓ) (z : ℝ) : Triple ℓ :=
  (fun i => e.1 i / z, fun i => e.2.1 i / √z, e.2.2)

private theorem load_bounds (P : Population ℓ) (i : Fin ℓ) :
    P.triple.1 i ≤ 2 ∧ P.triple.1 i ≤ 2 * P.triple.2.1 i := by
  have hi : Integrable (fun x : ℝ => x) (P.b i) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 2 ?_
    filter_upwards [P.support i] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hs : Integrable Real.sqrt (P.b i) := by
    refine Integrable.of_bound continuous_sqrt.measurable.aestronglyMeasurable 2 ?_
    filter_upwards [P.support i] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [hx.2]⟩
  unfold Population.triple
  constructor
  · simpa using integral_mono_ae hi (integrable_const (μ := P.b i) (2:ℝ))
      ((P.support i).mono fun _ ht => ht.2)
  · rw [← integral_const_mul]
    refine integral_mono_ae hi (hs.const_mul _) ?_
    filter_upwards [P.support i] with x hx
    change x ≤ 2 * √x
    have hh : √x ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [hx.2]⟩
    nlinarith [sqrt_nonneg x, sq_sqrt hx.1]

private theorem loadMean_diff (P : Population ℓ) (θ : Param ℓ) :
    |loadMean θ P.triple - 1| ≤ (ℓ : ℝ) * 2 * dist θ P.η := by
  have ht : loadMean P.η P.triple = 1 := P.mean_b
  rw [← ht]
  unfold loadMean
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin ℓ, 2 * dist θ P.η := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hq : 0 ≤ P.triple.1 i := integral_nonneg_of_ae
        ((P.support i).mono fun _ hx => hx.1)
      rw [← sub_mul, abs_mul, abs_of_nonneg hq, mul_comm, ← Real.dist_eq]
      exact mul_le_mul (load_bounds P i).1 ((dist_le_pi_dist θ.1 P.η.1 i).trans
        (by rw [Prod.dist_eq]; exact le_max_left _ _)) dist_nonneg (by norm_num)
    _ = _ := by simp [mul_assoc]

private theorem adjusted_admissible (P : Population ℓ) (hδ : 0 < δ)
    (hη : InBox δ R P.η) (hθ : InBox δ R θ) (ht : |P.τ| ≤ t)
    (hP : P.B ≤ B) (hB : cg θ * P.τ ^ 2 ≤ B) {z : ℝ}
    (hz : loadMean θ P.triple = z) (hl : 1 / 2 ≤ z) :
    Admissible θ t B (adjusted P.triple z) := by
  have he : Admissible P.η t B P.triple :=
    P.moments.admissible hδ hη ht (P.graph_level.trans_le hP)
  have hp : 0 < z := by linarith
  have hq (i) : P.triple.1 i / z ≤ 4 :=
    (div_le_iff₀ hp).mpr (by linarith [(load_bounds P i).1])
  have hs (i) : (P.triple.2.1 i / √z) ^ 2 ≤ P.triple.1 i / z := by
    rw [div_pow, sq_sqrt hp.le]
    exact div_le_div_of_nonneg_right (he.r_sq_le i) hp.le
  refine ⟨fun i => div_nonneg (he.q_nonneg i) hp.le, hq,
    fun i => div_nonneg (he.r_nonneg i) (sqrt_nonneg _), ?_, hs, ?_, ?_, ht, hB⟩
  · intro i
    change P.triple.2.1 i / √z ≤ 2
    nlinarith [(hs i).trans (hq i)]
  · change (∑ i, θ.1 i * (P.triple.1 i / z)) = 1
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact (div_eq_one_iff_eq hp.ne').mpr hz
  · have hh : z ≤ 2 * ∑ i, θ.1 i * P.triple.2.1 i := by
      rw [← hz, loadMean, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (load_bounds P i).2 (hδ.le.trans (hθ.weight i))
    change 1 / 8 ≤ ∑ i, θ.1 i * (P.triple.2.1 i / √z)
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [le_div_iff₀ (sqrt_pos.mpr hp)]
    nlinarith [sq_sqrt hp.le, sq_nonneg (√z - 1)]

private theorem adjusted_dist {z : ℝ} (hz : 0 < z)
    (he : Admissible θ t B (adjusted e z)) :
    dist (adjusted e z) e ≤ 4 * |z - 1| := by
  have aux (x y : ℝ) (hy : 0 < y) (hx₀ : 0 ≤ x / y) (hx : x / y ≤ 4)
      (h : |y - 1| ≤ |z - 1|) : dist (x / y) x ≤ 4 * |z - 1| := by
    rw [Real.dist_eq, show x / y - x = x / y * (1-y) by field_simp,
      abs_mul, abs_of_nonneg hx₀, abs_sub_comm]
    exact mul_le_mul hx h (abs_nonneg _) (by norm_num)
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (by positivity)).mpr ?_)
    (max_le ((dist_pi_le_iff (by positivity)).mpr ?_) ?_)
  · exact fun i => aux _ _ hz (he.q_nonneg i) (he.q_le i) le_rfl
  · intro i
    apply aux _ _ (sqrt_pos.mpr hz) (he.r_nonneg i) ((he.r_le i).trans (by norm_num))
    calc
      _ ≤ |√z - 1| * (√z + 1) := le_mul_of_one_le_right (abs_nonneg _) (by simp)
      _ = _ := by
        rw [← abs_of_pos (by positivity : 0 < √z + 1), ← abs_mul, mul_comm, ← sq_sub_sq,
          sq_sqrt hz.le, one_pow]
  · change dist e.2.2 e.2.2 ≤ _
    rw [dist_self]
    positivity

private theorem avg_div (θ : Param ℓ) (v : Fin ℓ → ℝ) (z : ℝ) (k : ℕ) :
    avg θ (fun i => v i / z) k = avg θ v k / z := by
  simp only [avg, ← mul_div_assoc, Finset.sum_div]

private theorem raw_adjusted (θ : Param ℓ) (e : Triple ℓ) {z : ℝ} (hz : 0 < z) (i : Coord) :
    Degree.raw θ e i = z * Degree.raw θ (adjusted e z) i := by
  rcases i with k | ⟨j,k,l⟩
  · simp only [Degree.raw, adjusted, avg_div]
    field_simp
  · simp only [Degree.raw, adjusted, avg_div]
    have hr := sqrt_pos.mpr hz
    field_simp
    rw [sq_sqrt hz.le]

variable [NeZero ℓ]

private theorem vector_adjusted {z : ℝ} (hz : 0 < z)
    (hδ : 0 < δ) (hθ : InBox δ R θ) (hB : B < 1) (he : Admissible θ t B (adjusted e z)) :
    vector θ (fromTriple θ e) = z • vector θ (fromTriple θ (adjusted e z)) := by
  have hs : Summable (fun i => Degree.raw θ e i ^ 2) := by
    simp_rw [raw_adjusted θ e hz, mul_pow]
    exact (summable_admissible hδ hθ hB he).mul_left _
  rw [vector_triple hδ hθ hB he, vector, coordinate_eq, dite_eq_left hs]
  apply lp.ext
  funext i
  exact raw_adjusted θ e hz i

private theorem vector_sub_norm {η' : Param ℓ} {e' : Triple ℓ} (hδ : 0 < δ)
    (hη : InBox δ R η) (hη' : InBox δ R η') (hB : B < 1)
    (he : Admissible η t B e) (he' : Admissible η' t B e') :
    ‖vector η (fromTriple η e) - vector η' (fromTriple η' e')‖ =
      √(∑' i, (Degree.raw η e i - Degree.raw η' e' i)^2) := by
  rw [vector_triple hδ hη hB he, vector_triple hδ hη' hB he']
  conv_lhs => rw [← sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  simp only [FunLike.coe_sub, Pi.sub_apply, Real.inner_apply, sq]
  rfl

/-- A uniform local Lipschitz estimate for the actual, unnormalized
generating vector, with the conditional loading laws kept fixed. -/
theorem generating_transport (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R)
    (ht : t < 1) (hB : B < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Population ℓ) (θ : Param ℓ),
      InBox δ R P.η → InBox δ R θ → |P.τ| ≤ t → P.B ≤ B → cg θ * P.τ^2 ≤ B →
      (ℓ : ℝ) * 2 * dist θ P.η ≤ 1 / 2 →
      0 < ‖vector θ (fromTriple θ P.triple)‖ ∧
      ‖vector θ (fromTriple θ P.triple) - vector P.η (fromTriple P.η P.triple)‖ ≤
        K * paramDistance θ P.η := by
  obtain ⟨L,hL,hlip⟩ := raw_lipschitz (ℓ := ℓ) hδ hR ht hB
  let H := √(16 + R * 16 / (1-B))
  let K := (ℓ : ℝ) * 2 * H + L * (1 + 4 * ((ℓ : ℝ) * 2))
  have hK : 0 ≤ K := by unfold K H; positivity
  refine ⟨K, hK, ?_⟩
  intro P θ hη hθ hτ hP hsub hnear
  let z := loadMean θ P.triple
  let e := adjusted P.triple z
  have hz : |z - 1| ≤ (ℓ : ℝ) * 2 * dist θ P.η := loadMean_diff P θ
  have hl : 1/2 ≤ z := by linarith only [(abs_le.mp (hz.trans hnear)).1]
  have hp : 0 < z := by linarith
  have he : Admissible θ t B e := adjusted_admissible P hδ hη hθ hτ hP hsub rfl hl
  have ht' : Admissible P.η t B P.triple :=
    P.moments.admissible hδ hη hτ (P.graph_level.trans_le hP)
  let x := vector θ (fromTriple θ e)
  let y := vector P.η (fromTriple P.η P.triple)
  have hx : ‖x‖ = rawNorm θ e := by
    rw [show x = _ from vector_triple hδ hθ hB he, lift_norm]
    rfl
  have hpos : 0 < ‖x‖ := hx.trans_gt (rawNorm_pos hδ hθ ht hB he)
  have hu : ‖x‖ ≤ H := hx.trans_le (rawNorm_le hδ hθ ht hB he)
  rw [vector_adjusted (e := P.triple) hp hδ hθ hB he]
  change 0 < ‖z • x‖ ∧ ‖z • x - y‖ ≤ K * paramDistance θ P.η
  refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]; exact mul_pos hp hpos, ?_⟩
  have hd : dist (θ,e) (P.η,P.triple) ≤ (1 + 4 * ((ℓ : ℝ)*2)) * dist θ P.η := by
    rw [Prod.dist_eq]
    refine max_le ?_ ((adjusted_dist hp he).trans ?_)
    · nlinarith only [show 0 ≤ (ℓ : ℝ) * 2 * dist θ P.η by exact (abs_nonneg _).trans hz]
    · linarith only [hz, dist_nonneg (x := θ) (y := P.η)]
  have hxy : ‖x - y‖ ≤ L * ((1 + 4 * ((ℓ : ℝ)*2)) * dist θ P.η) := by
    rw [show ‖x-y‖ = _ from vector_sub_norm hδ hθ hη hB he ht']
    exact (hlip _ _ _ _ hθ hη he ht').trans (mul_le_mul_of_nonneg_left hd hL.le)
  calc
    _ ≤ ‖z • x - x‖ + ‖x-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (ℓ : ℝ) * 2 * dist θ P.η * H + L * ((1 + 4 * ((ℓ : ℝ)*2)) * dist θ P.η) := by
        rw [show z • x - x = (z-1) • x by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs]
        exact add_le_add (mul_le_mul hz hu (norm_nonneg _) ((abs_nonneg _).trans hz)) hxy
    _ = K * dist θ P.η := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paramDistance_bounds _ _).1 hK

end GraphClustering.Path.Basis
end
