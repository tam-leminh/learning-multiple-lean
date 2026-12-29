module

public import PathMatrix
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GCongr

@[expose] public section
open Matrix
open scoped RealInnerProductSpace
namespace GraphClustering.Path
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {n : ℕ}

/-- The unit vector f corresponding to an unnormalized profile. -/
def profile (x : E) : E := ‖x‖⁻¹ • x

theorem profile_unit (x : E) (h : 0 < ‖x‖) : ‖profile x‖ = 1 := by
  rw [profile, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

private theorem rescale {z δ r : ℝ} (hd : 0 < δ) (hr : r ≤ δ ^ 2)
    {x : E} (hx : 2 * δ ≤ ‖x‖) (hz : |z - ‖x‖ ^ 2| ≤ r) :
    0 < z ∧ δ ≤ Real.sqrt z ∧ ‖(Real.sqrt z)⁻¹ • x - profile x‖ ≤ r / δ ^ 2 ∧
    ‖(Real.sqrt z)⁻¹ • x‖ ≤ 2 := by
  have hl : δ ^ 2 ≤ z := by
    nlinarith [(abs_le.mp hz).1, pow_le_pow_left₀ (by positivity : 0 ≤ 2 * δ) hx 2]
  have hzpos := lt_of_lt_of_le (by positivity : 0 < δ ^ 2) hl
  have hroot := Real.le_sqrt_of_sq_le hl
  have hrootpos := hd.trans_le hroot
  have hxp : 0 < ‖x‖ := by linarith
  have hdif : |‖x‖ - Real.sqrt z| * δ ≤ r := by
    calc
      _ ≤ |‖x‖ - Real.sqrt z| * (‖x‖ + Real.sqrt z) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |z - ‖x‖ ^ 2| := by
        rw [← abs_of_pos (add_pos hxp hrootpos), ← abs_mul, mul_comm, ← sq_sub_sq,
          Real.sq_sqrt hzpos.le, abs_sub_comm]
      _ ≤ _ := hz
  have hdiff : ‖(Real.sqrt z)⁻¹ • x - profile x‖ ≤ r / δ ^ 2 := by
    rw [profile, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hs (b : ℝ) : |b| * ‖x‖ = |b * ‖x‖| := by rw [abs_mul, abs_of_pos hxp]
    rw [hs]
    have he : ((Real.sqrt z)⁻¹ - ‖x‖⁻¹) * ‖x‖ = (‖x‖ - Real.sqrt z) / Real.sqrt z := by
      field_simp
    rw [he, abs_div, abs_of_pos hrootpos, div_le_div_iff₀ hrootpos (by positivity)]
    calc
      _ = |‖x‖ - Real.sqrt z| * δ * δ := by ring
      _ ≤ r * Real.sqrt z := mul_le_mul hdif hroot hd.le ((abs_nonneg _).trans hz)
  refine ⟨hzpos, hroot, hdiff, ?_⟩
  have hs := hdiff.trans ((div_le_one (by positivity : 0 < δ ^ 2)).mpr hr)
  have h := norm_add_le ((Real.sqrt z)⁻¹ • x - profile x) (profile x)
  rw [sub_add_cancel, profile_unit x hxp] at h
  linarith

/-- Inputs from (46) on one realization, including the moment bounds for
orders two and four. S' is the generating vector at the fitted degree law.
The candidate index type can be infinite. -/
structure RawBounds (K : ι → Mat n) (X : Vec n) (S' : E) (R : ι → E) (M r : ℝ) : Prop where
  symm : ∀ i, (K i).IsSymm
  openForm : ∀ i, |form (K i) X - ⟪S', R i⟫| ≤ r
  mixed : ∀ i j, |innerTrace (K i) (K j) - ⟪R i, R j⟫| ≤ r
  second : ∀ i, form (K i ^ 2) X ≤ M ^ 2
  fourth : ∀ i, form (K i ^ 4) X ≤ M ^ 2
  trace4 : ∀ i, ((K i) ^ 4).trace / n ≤ M

/-- Explicit constants for (38). -/
def signalFactor (M δ : ℝ) := M * (1 / δ + 2 + M / δ ^ 2)
def traceFactor (δ : ℝ) := 4 / δ ^ 2
def momentCap (M δ : ℝ) := M / δ + M / δ ^ 2 + M / δ ^ 4

/-- All the deterministic conclusions of (38) at a single n. The two extra
identities specify the matrix hypotheses used to apply (54). -/
structure MixedBounds (K : ι → Mat n) (X : Vec n) (S : E) (R : ι → E)
    (ν lam M δ r : ℝ) : Prop where
  z : ∀ i, |Z (K i) - ‖R i‖ ^ 2| ≤ r
  positive : ∀ i, 0 < Z (K i)
  symm : ∀ i, (normalized (K i)).IsSymm
  trace : ∀ i, ((normalized (K i)) ^ 2).trace = (n : ℝ)
  openForm : ∀ i, |ν * form (normalized (K i)) X -
    Real.sqrt lam * ⟪profile S, profile (R i)⟫| ≤ signalFactor M δ * r
  mixed : ∀ i j, |innerTrace (normalized (K i)) (normalized (K j)) -
    ⟪profile (R i), profile (R j)⟫| ≤ traceFactor δ * r
  moments : ∀ i, length (normalized (K i) *ᵥ X) + length ((normalized (K i)) ^ 2 *ᵥ X) +
    ((normalized (K i)) ^ 4).trace / n ≤ momentCap M δ

private theorem moments_normalized {K : Mat n} {X : Vec n} {M δ : ℝ}
    (h : K.IsSymm) (h1 : form (K ^ 2) X ≤ M ^ 2) (h2 : form (K ^ 4) X ≤ M ^ 2)
    (h4 : (K ^ 4).trace / n ≤ M) (hM : 0 ≤ M) (hd : 0 < δ) (hz : δ ≤ Real.sqrt (Z K)) :
    length (normalized K *ᵥ X) + length ((normalized K) ^ 2 *ᵥ X) +
      ((normalized K) ^ 4).trace / n ≤ momentCap M δ := by
  have a : length (K *ᵥ X) ≤ M := le_trans (le_abs_self _)
    (abs_le_of_sq_le_sq ((length_sq h X).le.trans h1) hM)
  have b : length (K ^ 2 *ᵥ X) ≤ M := by
    have hsq := length_sq (h.pow 2) X
    rw [← pow_mul] at hsq
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq (hsq.le.trans h2) hM)
  have hfirst := normalized_length K X 1
  rw [pow_one, pow_one, pow_one] at hfirst
  rw [hfirst, normalized_length, normalized_trace_pow, momentCap]
  exact add_le_add (add_le_add (div_le_div₀ hM a hd hz)
    (div_le_div₀ hM b (by positivity) (pow_le_pow_left₀ hd.le hz 2)))
    (div_le_div₀ hM h4 (by positivity) (pow_le_pow_left₀ hd.le hz 4))

/-- From the raw estimates (46) to (38), simultaneously over the candidate
family. S is the true generating vector and S' uses the fitted degree law.
The bound on their difference is only needed for the open form. -/
theorem raw_to_mixed {K : ι → Mat n} {X : Vec n} {S S' : E} {R : ι → E}
    {ν lam M δ r : ℝ} (hd : 0 < δ) (hr : 0 ≤ r) (hsmall : r ≤ δ ^ 2)
    (hlower : ∀ i, 2 * δ ≤ ‖R i‖) (hS : 0 < ‖S‖) (hM : ‖S‖ ≤ M)
    (hν : 0 ≤ ν) (hνM : ν ≤ M) (hlam : ν * ‖S‖ = Real.sqrt lam)
    (hfit : ‖S' - S‖ ≤ r) (hraw : RawBounds K X S' R M r) :
    MixedBounds K X S R ν lam M δ r := by
  have hz (i : ι) : |Z (K i) - ‖R i‖ ^ 2| ≤ r := by
    simpa only [innerTrace_self, real_inner_self_eq_norm_sq] using hraw.mixed i i
  have ha (i : ι) := rescale hd hsmall (hlower i) (hz i)
  let w (i : ι) := Real.sqrt (Z (K i))
  let U (i : ι) := (w i)⁻¹ • R i
  have hw (i : ι) : δ ≤ w i := (ha i).2.1
  have hwp (i : ι) := hd.trans_le (hw i)
  have hu (i : ι) : ‖U i - profile (R i)‖ ≤ r / δ ^ 2 := (ha i).2.2.1
  have hu2 (i : ι) : ‖U i‖ ≤ 2 := (ha i).2.2.2
  have hf (i : ι) : ‖profile (R i)‖ = 1 := profile_unit _ ((by positivity : 0 < 2 * δ).trans_le (hlower i))
  refine ⟨hz, fun i => (ha i).1, fun i => normalized_symm (hraw.symm i),
    fun i => normalized_trace (ha i).1, ?_, ?_, fun i =>
    moments_normalized (hraw.symm i) (hraw.second i) (hraw.fourth i)
      (hraw.trace4 i) (hν.trans hνM) hd (hw i)⟩
  · intro i
    have hid : Real.sqrt lam * ⟪profile S, profile (R i)⟫ = ν * ⟪S, profile (R i)⟫ := by
      rw [← hlam, profile, real_inner_smul_left]
      field_simp
    rw [hid, ← mul_sub, abs_mul, abs_of_nonneg hν]
    have h1 : |form (normalized (K i)) X - ⟪S', U i⟫| ≤ r / δ := by
      unfold U w
      rw [normalized_form, real_inner_smul_right, mul_comm _ ⟪S', R i⟫,
        ← div_eq_mul_inv, ← sub_div, abs_div, abs_of_pos (hwp i)]
      exact div_le_div₀ hr (hraw.openForm i) hd (hw i)
    have h2 : |⟪S', U i⟫ - ⟪S, U i⟫| ≤ r * 2 := by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hfit (hu2 i) (norm_nonneg _) hr)
    have h3 : |⟪S, U i⟫ - ⟪S, profile (R i)⟫| ≤ M * (r / δ ^ 2) := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hM (hu i) (norm_nonneg _) (hν.trans hνM))
    have h4 := (abs_sub_le _ _ _).trans (add_le_add h1
      ((abs_sub_le _ _ _).trans (add_le_add h2 h3)))
    exact (mul_le_mul hνM h4 (abs_nonneg _) (hν.trans hνM)).trans
      (le_of_eq (by unfold signalFactor; ring))
  · intro i j
    have h1 : |innerTrace (normalized (K i)) (normalized (K j)) - ⟪U i, U j⟫| ≤ r / δ ^ 2 := by
      have hid : ⟪U i, U j⟫ = ⟪R i, R j⟫ / (w i * w j) := by
        unfold U
        rw [real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]
        ring
      rw [hid, normalized_innerTrace]
      change |innerTrace (K i) (K j) / (w i * w j) - _| ≤ _
      rw [← sub_div, abs_div, abs_of_pos (mul_pos (hwp i) (hwp j))]
      refine div_le_div₀ hr (hraw.mixed i j) (by positivity) ?_
      rw [sq]
      exact mul_le_mul (hw i) (hw j) hd.le (hwp i).le
    have h2 : |⟪U i, U j⟫ - ⟪profile (R i), U j⟫| ≤ r / δ ^ 2 * 2 := by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hu i) (hu2 j) (norm_nonneg _) (by positivity))
    have h3 : |⟪profile (R i), U j⟫ - ⟪profile (R i), profile (R j)⟫| ≤ r / δ ^ 2 := by
      rw [← inner_sub_right]
      apply (abs_real_inner_le_norm _ _).trans
      rw [hf i, one_mul]
      exact hu j
    have h4 := (abs_sub_le _ _ _).trans (add_le_add h1
      ((abs_sub_le _ _ _).trans (add_le_add h2 h3)))
    exact h4.trans (le_of_eq (by unfold traceFactor; ring))

/-- The rate n^{-1/3} in (38). -/
def scale (n : ℕ) := (n : ℝ) ^ (-(1 / 3 : ℝ))

/-- The geometric path cutoff from (36) controls the omitted tail at this rate. -/
theorem cutoff_rate {B : ℝ} {L : ℕ} (hn : 0 < n) (hb : 0 ≤ B)
    (hcut : (n : ℝ) * B ^ (3 * L) ≤ 1) : B ^ L ≤ scale n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcube : (B ^ L) ^ 3 ≤ (n : ℝ)⁻¹ := by
    rw [← pow_mul, Nat.mul_comm L 3, ← one_div, le_div_iff₀ hn', mul_comm]
    exact hcut
  have hroot := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast_mul (by positivity), Real.inv_rpow hn'.le,
    show (↑(3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hroot
  rw [scale, Real.rpow_neg hn'.le]
  exact hroot

/-- Instantiate the simultaneous transfer with the centered path matrices.
The parameter L and candidate family may depend on n and the fit. -/
theorem paths_to_mixed {d : Data n} {L : ℕ} {e : ι → Candidate} {z b : Vec n}
    {S S' : E} {R : ι → E} {ν lam M δ C : ℝ}
    (hd : 0 < δ) (hC : 0 ≤ C) (hsmall : C * scale n ≤ δ ^ 2)
    (hlower : ∀ i, 2 * δ ≤ ‖R i‖) (hS : 0 < ‖S‖) (hM : ‖S‖ ≤ M)
    (hν : 0 ≤ ν) (hνM : ν ≤ M) (hlam : ν * ‖S‖ = Real.sqrt lam)
    (hfit : ‖S' - S‖ ≤ C * scale n)
    (hopen : ∀ i, |form (raw d L (e i)) (signal z b) - ⟪S', R i⟫| ≤ C * scale n)
    (hmix : ∀ i j, |innerTrace (raw d L (e i)) (raw d L (e j)) - ⟪R i, R j⟫| ≤ C * scale n)
    (h2 : ∀ i, form ((raw d L (e i)) ^ 2) (signal z b) ≤ M ^ 2)
    (h4 : ∀ i, form ((raw d L (e i)) ^ 4) (signal z b) ≤ M ^ 2)
    (ht : ∀ i, ((raw d L (e i)) ^ 4).trace / n ≤ M) :
    MixedBounds (fun i => raw d L (e i)) (signal z b) S R ν lam M δ (C * scale n) :=
  raw_to_mixed hd (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsmall
    hlower hS hM hν hνM hlam hfit ⟨fun i => raw_symm d L (e i), hopen, hmix, h2, h4, ht⟩

end
end GraphClustering.Path

