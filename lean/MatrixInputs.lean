module

public import MatrixInputsScores
public import ReplicateRegular

/-! Appendix I, Step 1 for the three-group model. The same event of latent standard
Gaussians controls all parameters, candidates, coefficient vectors and cutoffs. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Three GraphClustering.Replicate GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle GraphClustering.Inference
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.MatrixInputs

variable {m n p : ℕ} {b : ℝ} {r : Rows n} {θ ϕ ψ : Law}

variable {C : ℝ} {x : Sources m n p}

def constant (m : ℕ) (b : ℝ) : ℝ := max 16 (max b (2 * m))

theorem constant_lower (m : ℕ) (b : ℝ) : 16 ≤ constant m b := le_max_left _ _

theorem constant_one (m : ℕ) (b : ℝ) : 1 ≤ constant m b :=
  (show (1:ℝ) ≤ 16 by norm_num).trans (constant_lower m b)

theorem constant_aspect (m : ℕ) (b : ℝ) : b ≤ constant m b :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem constant_size (m : ℕ) (b : ℝ) : 2 * (m:ℝ) ≤ constant m b :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Uniformity over candidate lists follows from quantifying over all three-group laws. -/
structure Valid (r : Rows n) (x : Sources m n p) (C : ℝ) : Prop where
  positive : 0 < n ∧ 0 < p
  log_size : 1 ≤ log n
  lower : 16 ≤ C
  size : 2 * (m:ℝ) ≤ C
  aspect : Diag.Aspect (Fin n) (Fin p) C
  direction : ∀ i, |‖(x i).2.1‖^2 / p - 1| ≤ Path.scale n
  block : ∀ θ : Law, ∀ i k,
    |(∑ a ∈ r.part k, scaleRows r θ (x i).2.2 a ^ 2) / (r.part k).card - θ.q k| ≤
      Path.scale n
  shift : ∀ θ ϕ : Law, ∀ i, |level r θ ϕ (x i) - dot θ.f ϕ.f| ≤ 5 * Path.scale n
  nonneg : ∀ θ ϕ : Law, ∀ i, 0 ≤ level r θ ϕ (x i)
  mixed : ∀ ϕ ψ : Law, Path.innerTrace (weight r ϕ) (weight r ψ) = dot ϕ.f ψ.f
  normalized : ∀ ϕ : Law, Path.innerTrace (weight r ϕ) (weight r ϕ) = 1
  overlap : ∀ ϕ ψ : Law, 1/6 ≤ dot ϕ.f ψ.f ∧ dot ϕ.f ψ.f = 1 - gap ϕ ψ ^ 2 / 2
  operator : ∀ ϕ : Law, ∀ y, ‖H r ϕ y‖ ≤ 2 * ‖y‖
  coordinate : ∀ θ ϕ : Law, ∀ i D (c : ℕ → ℝ), (∀ k ∈ Icc 3 D, |c k| ≤ C) →
    Diag.Hyp D C (log n) (coordinate r θ ϕ (x i) c)
  profile : ∀ θ ϕ : Law, ∀ i, (inputs r θ ϕ x i).Accurate (dot θ.f ϕ.f) 1 (5 * Path.scale n)
  pairs : ∀ θ ϕ : Law, ∀ D k i,
    Diag.Hyp D C (log n) (ScaleData.coordinates k (inputs r θ ϕ x) i)

theorem valid_of_good (hb : 1 ≤ b) (hs : Side n p b) (hL : 1 ≤ log n)
    (hx : x ∈ good r m p b) (hC : constant m b ≤ C) : Valid r x C := by
  have h16 := (constant_lower m b).trans hC
  refine ⟨⟨hs.hn, hs.hp⟩, hL, h16, (constant_size m b).trans hC,
    Replicate.aspect hs ((constant_aspect m b).trans hC), ?_,
    fun θ i => single_block θ hb hs.hn (hx i),
    fun θ ϕ i => level_profile θ ϕ hb hs (hx i),
    fun θ ϕ i => level_nonneg r θ ϕ (x i),
    normalized_mixed r hs.hn, normalized_self r hs.hn,
    fun ϕ ψ => ⟨MatrixGeo.dot_lower ϕ ψ, dot_gap ϕ ψ⟩, weight_size r,
    fun θ ϕ i _ _ hc => coordinate_hyp θ ϕ hb hs (hx i) h16 hL hc,
    fun θ ϕ i => accurate θ ϕ hb hs (hx i),
    fun θ ϕ _ k i => inputs_hyp θ ϕ hb hs hx h16 hL k i⟩
  intro i
  have h := single_radial hb hs (hx i)
  rw [U, scaled_sq] at h
  linarith [scale_pos hs.hn]

theorem Valid.hyp (h : Valid r x C) (θ ϕ : Law) (i : Fin m)
    (D : ℕ) {c : ℕ → ℝ} (hc : ∀ k ∈ Icc 3 D, |c k| ≤ 1) :
    Diag.Hyp D C (log n) (MatrixInputs.coordinate r θ ϕ (x i) c) :=
  h.coordinate θ ϕ i D c fun k hk => (hc k hk).trans (by linarith [h.lower])

theorem Valid.prefix_hyp (h : Valid r x C) (θ ϕ : Law) (i : Fin m) (D j : ℕ) :
    Diag.Hyp D C (log n) (prefixCoords r θ ϕ x j i) :=
  h.hyp θ ϕ i D (fun k _ => through_le _ k)

theorem Valid.level_bound (h : Valid r x C) (θ ϕ : Law) (i : Fin m) :
    |level r θ ϕ (x i)| ≤ 1 + C * log n * Path.scale n := by
  have h' := (h.hyp θ ϕ i 0 (c := fun _ => 1) (by simp)).level
  rw [coordinate_level, Fintype.card_fin, neg_div] at h'
  exact h'

/-- Appendix I, Step 1 (formerly Appendix H). The cost and the event do not depend on a parameter,
a list or a horizon. The diagonal hypotheses are valid at every cutoff. -/
theorem appendixH_step1 (m : ℕ) (hb : 1 ≤ b) :
    1 ≤ constant m b ∧ Tendsto (cost m b) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b → ∀ r : Rows n,
      MeasurableSet (good r m p b) ∧ law m n p (good r m p b)ᶜ ≤ cost m b n ∧
      ∀ x ∈ good r m p b, Valid r x (constant m b) := by
  refine ⟨constant_one _ _, cost_zero m hb, ?_⟩
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1)] with n hn
  exact fun p hs r => ⟨measurable_good _ _ _ _, failure_bound r m hb hs,
    fun _ hx => valid_of_good hb hs hn hx le_rfl⟩

theorem valid_transfer (r : Rows n) (θ : Law) (hb : 1 ≤ b) (hs : Side n p b)
    (hL : 1 ≤ log n) (hC : constant m b ≤ C) {B : Set (View Unit m n p)}
    (hB : MeasurableSet B) {δ : ℝ≥0∞}
    (h : ∀ x, Valid r x C → raw m n p (observe r θ x ⁻¹' B) ≤ δ) :
    groupView r θ m p B ≤ cost m b n + δ :=
  transfer r θ hb hs hB fun x hx => h x (valid_of_good hb hs hL hx hC)

theorem Valid.near (h : Valid r x C) {known : Bool} {v : ℝ}
    (ha : MatrixGeo.Admissible known v θ) (j : ℕ) :
    ∃ ϕ ∈ MatrixGeo.candidates known v j, gap θ ϕ < MatrixGeo.spacing j ∧
      |θ.target - ϕ.target| < 24 * MatrixGeo.spacing j ∧
      ∀ i, |level r θ ϕ (x i) - 1| ≤ 5 * Path.scale n + MatrixGeo.spacing j ^ 2 / 2 := by
  obtain ⟨ϕ, hϕ, hg, ht, hu⟩ := MatrixGeo.candidates_cover ha j
  refine ⟨ϕ, hϕ, hg, ht, fun i => ?_⟩
  have hs := h.shift θ ϕ i
  rw [abs_le] at hs ⊢
  constructor <;> linarith [(gap_bound θ ϕ).2, sq_nonneg (MatrixGeo.spacing j)]

end GraphClustering.MatrixInputs
end
