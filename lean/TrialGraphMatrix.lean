module

public import TrialGrid
public import TrialRaw

/-! Uniform comparison of the color-coded graph weights with fitted profiles. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Classical Topology
namespace GraphClustering.TrialSearch

open Degree LocalLaw CandidateNet Inference PairTest GraphInputs

variable {ℓ n p k : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ} {ξ : Param ℓ}
    {B₁ B₂ C D c l b Λ K r σ : ℝ} {e : Triple ℓ} {i : Index ℓ n}

open Replicate Matrix
open scoped Matrix.Norms.Frobenius

variable {v : Vertex n ℓ} {J : ℕ} {colors : GraphApprox.Colors n B₂ J}
    {A A' : Path.Mat n} {x : Probe.E n} {B : ℝ} {w : Probe.E p}

theorem raw_one (S : Setup F B₁) (hξ : InBox (F.δ/2) (F.R+1) ξ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) :
    1 ≤ ‖initial ξ e‖ := by
  have hd := half_pos F.positive
  rw [initial, norm_raw hd hξ S.upper he.toAdmissible, rawNorm_eq hd hξ S.upper he.toAdmissible]
  apply Real.one_le_sqrt.mpr
  refine (Reference.vertex_one hd hξ he.toAdmissible).trans (le_add_of_nonneg_right ?_)
  rw [← sq]
  exact div_nonneg (mul_nonneg (mul_nonneg (mean_pos hd hξ).le (sq_nonneg _)) (sq_nonneg _))
    (sub_nonneg.mpr (he.subcritical.trans S.upper.le))

theorem color_screen {d : Path.Data n} {L R : ℕ} {z : Path.Color.Draws n L R}
    {e : Path.Candidate} (hs : Path.Approx.Small n (1/10) 2)
    (ha : Path.Approx.Accurate d z) (he : Path.Basis.Bounded 1 4 e)
    (hz : 1 - 1/10 ≤ Path.Z (Path.raw d L e)) :
    1/2 ≤ Path.Z (Path.Approx.raw d z e) ∧
    Path.Approx.Near (Path.normalized (Path.raw d L e))
      (Path.normalized (Path.Approx.raw d z e)) (Path.Approx.tolerance n (1/10)) := by
  have hl : 9/10 ≤ √(Path.Z (Path.raw d L e)) := le_sqrt_of_sq_le (by linarith)
  refine ⟨?_, (Path.Approx.near_of_accurate hs.size (by norm_num : (0:ℝ) < 1/10)
    hs.raw ha he (by linarith)).2⟩
  have hm := (abs_norm_sub_norm_le (Path.Approx.raw d z e) (Path.raw d L e)).trans
    (Path.Approx.raw_error ha he)
  rw [Path.Approx.norm_factor hs.size (Path.Approx.raw_symm d z e),
    Path.Approx.norm_factor hs.size (Path.raw_symm d L e), ← sub_mul, abs_mul,
    abs_of_nonneg (sqrt_nonneg _)] at hm
  have ht := (le_mul_of_one_le_right (abs_nonneg _) (one_le_sqrt.mpr hs.size)).trans
    (hm.trans hs.raw.le)
  have hx : 4/5 ≤ √(Path.Z (Path.Approx.raw d z e)) := by
    linarith only [hl, (abs_le.mp ht).1]
  have h := pow_le_pow_left₀ (by norm_num) hx 2
  rw [Real.sq_sqrt (Path.Z_nonneg (Path.Approx.raw_symm d z e))] at h
  linarith only [h]

theorem color_square {ε : ℝ} (hn : 1 ≤ (n:ℝ))
    (h : Path.Approx.Near A A' ε) (hx : Path.length x.ofLp ≤ 2) (hs : 4 * (n:ℝ)^2 * ε ≤ n) :
    Path.length (A'^2 *ᵥ x.ofLp) ≤ Path.length (A^2 *ᵥ x.ofLp) + 1 := by
  have he := (norm_nonneg _).trans h.error
  have hu : ‖A'^2 - A^2‖ ≤ ε * n + n * ε := by
    rw [show A'^2 - A^2 = (A' - A) * A' + A * (A' - A) by rw [sq, sq, sub_mul, mul_sub]; abel]
    exact norm_add_le_of_le ((norm_mul_le _ _).trans
      (mul_le_mul h.error (h.norm_right.le.trans (Path.Approx.sqrt_le_nat hn)) (norm_nonneg _) he))
      ((norm_mul_le _ _).trans (mul_le_mul
        (h.norm_left.le.trans (Path.Approx.sqrt_le_nat hn)) h.error
        (norm_nonneg _) (Nat.cast_nonneg _)))
  have hv : Path.length ((A'^2-A^2) *ᵥ x.ofLp) ≤ 1 := by
    rw [Path.Approx.length_col, replicateCol_mulVec]
    rw [Path.Approx.length_col] at hx
    refine (frobenius_norm_mul _ _).trans ((mul_le_mul hu hx (norm_nonneg _)
      (by positivity)).trans ?_)
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hn)
    linarith only [hs]
  rw [Path.Approx.length_col, Path.Approx.length_col, ← sub_le_iff_le_add']
  refine (norm_sub_norm_le _ _).trans ?_
  rw [Path.Approx.length_col, sub_mulVec] at hv
  exact hv

theorem color_moments (hs : Path.Approx.Small n (1/10) 2)
    (h : Path.Approx.Near A A' (Path.Approx.tolerance n (1/10))) (hx : ‖x‖ ≤ 2)
    (hm : Path.length (A *ᵥ x.ofLp) + Path.length (A^2 *ᵥ x.ofLp) + (A^4).trace / n ≤ D) :
    ‖x‖ + ‖operator A' x‖ + ‖(operator A' ^ 2) x‖ + Probe.tr (operator A' ^ 4)/n ≤ D + 5 ∧
    (A'^4).trace ≤ (D+1)*n := by
  have hn := zero_lt_one.trans_le hs.size
  have hx' : Path.length x.ofLp ≤ 2 := (norm_dot x).trans_le hx
  have h₂ := color_square hs.size h hx' hs.fourth
  have he := (norm_nonneg _).trans h.error
  have h₁ : Path.length (A' *ᵥ x.ofLp) - Path.length (A *ᵥ x.ofLp) ≤ 1 := by
    refine (abs_le.mp (h.length_sub hx')).2.trans ?_
    apply le_of_mul_le_mul_left _ hn
    have hne : (1:ℝ) ≤ n := hs.size
    linarith only [hs.fourth, mul_nonneg (show 0 ≤ 2 * (n:ℝ) * (2*n-1) by
      have : 0 ≤ 2*(n:ℝ)-1 := by linarith
      positivity) he]
  have h₄ := (abs_le.mp ((h.fourth hs.size).trans hs.fourth)).2
  have ht : (A'^4).trace / n - (A^4).trace / n ≤ 1 := by
    rw [← sub_div, div_le_iff₀ hn, one_mul]
    exact h₄
  have happ := norm_operator A' x 1
  rw [pow_one,pow_one] at happ
  rw [happ, norm_operator, trace_operator_pow]
  constructor
  · linarith only [hx,hm,h₁,h₂,ht]
  · rw [← div_le_iff₀ hn]
    have h₀ (y : Path.Vec n) : 0 ≤ Path.length y := sqrt_nonneg _
    linarith only [ht, hm, h₀ (A *ᵥ x.ofLp), h₀ (A^2 *ᵥ x.ofLp)]

/-- Conditions shared by all attenuation levels for a single path weight. -/
structure MatrixControl (P : Population ℓ) (l u M E : ℝ)
    (x : Probe.E n) (A A' : Path.Mat n) : Prop where
  weight : WeightOK (operator A')
  moments : ‖x‖ + ‖operator A' x‖ + ‖(operator A' ^ 2) x‖ +
    Probe.tr (operator A' ^ 4) / n ≤ M + 5
  screen : (A'^4).trace ≤ (M+1)*n
  form : |P.ν * ⟪x, operator A x⟫ - √l * u| ≤ E * Path.scale n
  changeForm : |⟪x, operator A' x⟫ - ⟪x, operator A x⟫| ≤ Path.scale n / 2

theorem control_matrix (S : Setup F B₁) (hP : P ∈ F.atLevel l)
    (hs : Path.Approx.Small n (1/10) 2) (hc : c * Path.scale n ≤ 1/10)
    (h : Linked F B₁ B₂ P (CandidateNet.fit F v.1.2.1) v)
    (hv : v ∈ Good F B₁ B₂ D c C P) (hx : v ∈ GraphRetain.bounded n ℓ)
    (ha : GraphApprox.Accurate F B₂ v colors)
    (he : Valid (CandidateNet.fit F v.1.2.1) (F.weak/2) F.strong B₁ e) :
    1/2 ≤ Path.Z (GraphApprox.rawMatrix F B₂ colors v.1.2.1 v.1.2.2 e) ∧
    MatrixControl P l (affinity P (CandidateNet.fit F v.1.2.1) e)
      (Path.momentCap D (lower F)) (Path.signalFactor D (lower F) * c)
      (graphX v.1.1 v.2) (H F B₂ v e) (GraphApprox.H F B₂ colors v e) := by
  let ξ := CandidateNet.fit F v.1.2.1
  let j : GraphInputs.Trial F B₁ P ξ := ⟨(e,ξ), .inr ⟨rfl,he⟩⟩
  have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans_le hs.size)
  have hi := raw_one S (fit_box F hn v.1.2.1) he
  have hz : 1 - 1/10 ≤ Path.Z (rawMatrix F B₂ v.1.2.1 v.1.2.2 e) := by
    have h₁ := (abs_le.mp ((h.bounds hv).z j)).1
    change -(c * Path.scale n) ≤ Path.Z (rawMatrix F B₂ v.1.2.1 v.1.2.2 e) -
      ‖initial ξ e‖^2 at h₁
    linarith only [h₁, hc, pow_le_pow_left₀ (by norm_num) hi 2]
  have hb := (h.eligible _ _ j.property).1
  obtain ⟨hZ,hA⟩ := color_screen hs ha hb hz
  have hx' := graphX_norm hn v.1.1 hx
  have hm := (h.bounds hv).moments j
  have hu := color_moments hs hA hx' (by rw [graphX_eq]; exact hm :
    _ ≤ Path.momentCap D (lower F))
  refine ⟨hZ, ⟨⟨symm_operator hA.right, (trace_operator_pow _ _).trans
    (Path.normalized_trace ((by norm_num : (0:ℝ) < 1/2).trans_le hZ))⟩,hu.1,hu.2,?_,?_⟩⟩
  · rw [form_operator,graphX_eq,← hP.2.2,mul_assoc]
    exact (h.bounds hv).openForm j
  · rw [form_operator, form_operator]
    have hx'' : Path.length (graphX v.1.1 v.2).ofLp ≤ 2 := (norm_dot _).trans_le hx'
    refine (hA.form hx'').trans ?_
    have hε := (norm_nonneg _).trans hA.error
    linarith only [hs.signal,hε]

def span (F : Classes ℓ) (B₁ : ℝ) := √(16 + (F.R+1)*16/(1-B₁))

theorem scaled_strength (S : Setup F B₁) (hP : P ∈ F.atLevel l)
    (hl : 1 ≤ l) (hΛ : 1 ≤ Λ) (hσ : 1/(2*Λ) ≤ σ) (hσ' : σ ≤ 1)
    (hlevel : σ*l ≤ 1+1.01*r) (hr : r ≤ 1/4) :
    0 < σ ∧ 1/(2*Λ) ≤ √(σ*l) ∧ √(σ*l) ≤ 3/2 ∧
    P.ν*√σ ≤ 2 ∧ 1/2 ≤ P.ν*√σ*(Λ*span F B₁) := by
  have hΛ' : 0 < Λ := by linarith
  have hs : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hu : 1/(2*Λ) ≤ √(σ*l) := by
    refine hσ.trans (le_sqrt_of_sq_le ?_)
    rw [sq]
    exact (mul_le_of_le_one_right hs.le hσ').trans (le_mul_of_one_le_right hs.le hl)
  have hv : √(σ*l) ≤ 3/2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hp := original F hP
  obtain ⟨_,ht,_,he⟩ := Path.Basis.generating_calibration P (half_pos F.positive) hp.box
    F.strong_lt hp.strong S.upper (hp.level.trans S.lower.le) (le_refl _)
  have ha : P.ν * √σ * ‖initial P.η P.triple‖ = √(σ*l) := by
    rw [mul_right_comm, initial, he, hP.2.2, mul_comm, Real.sqrt_mul hs.le]
  have hν := P.strength
  have hh := raw_one S hp.box (true_valid S hP)
  refine ⟨hs,hu,hv,(le_mul_of_one_le_right (by positivity) hh).trans
    (ha.trans_le (by linarith)),?_⟩
  have hm : 1/(2*Λ) ≤ P.ν * √σ * span F B₁ :=
    hu.trans (ha.symm.trans_le (mul_le_mul_of_nonneg_left ht (by positivity)))
  linarith only [(div_le_iff₀ (by positivity : 0 < 2 * Λ)).mp hm]

variable {u M E : ℝ}

omit [NeZero ℓ] in
theorem MatrixControl.rate (h : MatrixControl P l u M E x A A')
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hν : P.ν*√σ ≤ 2)
    (hw : |‖Three.U w‖^2 - 1| ≤ Path.scale n) (hs : Path.scale n ≤ 1/2)
    (hu : |u| ≤ 1) (hl : √(σ*l) ≤ 3/2) :
    |(Replicate.spike (P.ν*√σ) x w).rate (operator A') - √(σ*l) * u| ≤
      (2*E+4) * Path.scale n := by
  have hp := P.strength
  have hn : 0 ≤ Path.scale n := by unfold Path.scale; positivity
  have ht : |√(σ*l) * u| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (sqrt_nonneg _) hu).trans (by linarith only [hl])
  have hf : |P.ν*√σ * ⟪x,operator A' x⟫ - √(σ*l) * u| ≤ (E+1)*Path.scale n := by
    rw [Real.sqrt_mul hσ.le, show P.ν*√σ * ⟪x,operator A' x⟫ - √σ*√l*u =
      √σ * (P.ν * ⟪x,operator A x⟫ - √l * u) +
      P.ν*√σ * (⟪x,operator A' x⟫ - ⟪x,operator A x⟫) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      abs_of_nonneg (show 0 ≤ P.ν*√σ by positivity)]
    exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (sqrt_le_one.mpr hσ')).trans h.form)
      (mul_le_mul hν h.changeForm (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  exact (radial_rate (by positivity) hw hs ht hf).trans_eq (by ring)

theorem MatrixControl.inputs (h : MatrixControl P l u M E x A A')
    (S : Setup F B₁) (hP : P ∈ F.atLevel l) (hl : 1 ≤ l) (hΛ : 1 ≤ Λ)
    (hside : Probe.Side n p b) (hb : b ≤ B) (hb₀ : 4 ≤ B) (hb₁ : 8*(Λ*span F B₁) ≤ B)
    (hb₂ : M+5 ≤ B) (hw : |‖Three.U w‖^2 - 1| ≤ Path.scale n) (hs : Path.scale n ≤ 1/2)
    (hu : |u| ≤ 1) (hu' : (2*E+4)*Path.scale n ≤ (1/(2*Λ))*u) (hu₀ : 0 ≤ u)
    (hr : 0 < r) (hr' : r ≤ 1/4) (he : (2*E+4)*Path.scale n ≤ r/40)
    (hσ : 1/(2*Λ) ≤ σ) (hσ' : σ ≤ 1) (hlevel : σ*l ≤ 1+1.01*r) :
    Probe.Inputs (Replicate.spike (P.ν*√σ) x w) (operator A') B 0 r ∧
    |(Replicate.spike (P.ν*√σ) x w).rate (operator A') - √(σ*l) * u| ≤ r/40 := by
  obtain ⟨ht,hlo,hhi,hν,hν'⟩ := scaled_strength S hP hl hΛ hσ hσ' hlevel hr'
  have ha := h.rate ht hσ' hν hw hs hu hhi
  have hp := P.strength
  refine ⟨?_, ha.trans he⟩
  have H := radial_regular h.weight hw hs
    (amp_lower (by linarith only [hb₀]) hb₁ hν' (by positivity) hν)
    (amp_upper hb₀ hν) (h.moments.trans hb₂)
  refine H.inputs (Replicate.Side.mono hside hb) le_rfl hr.le ?_
  have hlow := hu'.trans (mul_le_mul_of_nonneg_right hlo hu₀)
  have hhigh := (mul_le_of_le_one_right (sqrt_nonneg _) ((le_abs_self _).trans hu)).trans hhi
  rw [abs_le]
  constructor <;> linarith only [hlow,hhigh,(abs_le.mp ha).1,(abs_le.mp ha).2,he,hr']

end GraphClustering.TrialSearch
end
