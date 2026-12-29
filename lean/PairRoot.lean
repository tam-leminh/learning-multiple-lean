module

public import PairSigns

/-! Uniform control through both endpoints of the overlap interval. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}


def Center (ρ ω z : ℝ) := |z| ≤ ρ ∧ ω*(ρ+z^2) = (1+ρ)*z

theorem center_exists (hr : 0 < ρ) (hw : |ω| ≤ 1) : ∃ z, Center ρ ω z := by
  let f (x : ℝ) := (1+ρ)*x - ω*(ρ+x^2)
  have hh := abs_le.mp hw
  have h₁ : f (-ρ) ≤ 0 := by
    unfold f
    nlinarith [mul_le_mul_of_nonneg_right hh.1 (by positivity : 0 ≤ ρ+ρ^2)]
  have h₂ : 0 ≤ f ρ := by
    unfold f
    nlinarith [mul_le_mul_of_nonneg_right hh.2 (by positivity : 0 ≤ ρ+ρ^2)]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by linarith : -ρ ≤ ρ)
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc (f (-ρ)) (f ρ) from
      ⟨h₁,h₂⟩)
  exact ⟨z,abs_le.mpr hz,(sub_eq_zero.mp he).symm⟩

theorem avg_spin (ha : ∀ i, 0 ≤ a i) (hh : ∑ i, a i = 1) : |avg a spin| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simpa only [abs_mul,abs_spin,mul_one,abs_of_nonneg (ha _)] using hh

def penalty (ρ z : ℝ) := 1 + z^2/ρ

theorem penalty_range (hr : 0 < ρ) (hr' : ρ ≤ 1) (hz : |z| ≤ ρ) :
    1 ≤ penalty ρ z ∧ penalty ρ z ≤ 2 := by
  unfold penalty
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have hx : z^2 ≤ ρ := by nlinarith [sq_abs z,abs_nonneg z]
  linarith [(div_le_one hr).mpr hx]

theorem constant_moments (hr : 0 < ρ) (hr' : ρ < 1) (hh : ∑ i, a i = 1)
    (hc : Center ρ (avg a spin) z) :
    moment a (factor z) 1 ^ 2 + ρ * moment a (factor z) spin ^ 2 =
      (penalty ρ z)⁻¹ := by
  have hz := hc.1.trans_lt hr'
  have hd : 0 < 1-z^2 := by nlinarith [sq_abs z,abs_nonneg z]
  have hp : 0 < ρ+z^2 := by positivity
  have he : avg a spin = (1+ρ)*z/(ρ+z^2) := (eq_div_iff hp.ne').mpr hc.2
  have ho : avg a 1 = 1 := by simpa [avg] using hh
  have hh' : (fun i => spin i * spin i) = (1 : Color → ℝ) := by
    ext i
    exact (sq (spin i)).symm.trans (spin_sq i)
  rw [factor_moment a _ hz,factor_moment a _ hz,hh',ho,
    show (fun i => spin i * (1:Color → ℝ) i) = spin by ext; simp,he,penalty]
  field_simp
  ring

def Balanced (a : Color → ℝ) (k : ℝ) :=
  |avg a (fun i => bit i.1)| ≤ k ∧ |avg a (fun i => bit i.2)| ≤ k

theorem small_moment (hd : 0 < δ) (hz : |z| ≤ 1-δ)
    (f : Color → ℝ) (ha : |avg a f| ≤ K) (ha' : |avg a (fun i => spin i*f i)| ≤ K) :
    |moment a (factor z) f| ≤ 2*K/δ := by
  have hk := (abs_nonneg _).trans ha
  have hz' : |z| < 1 := by linarith
  have hh : δ ≤ 1-z^2 := by nlinarith [sq_abs z,abs_nonneg z]
  rw [factor_moment a _ hz',abs_div,abs_of_pos (hd.trans_le hh)]
  refine div_le_div₀ (by positivity) ((abs_sub _ _).trans ?_) hd hh
  rw [abs_mul]
  linarith [mul_le_of_le_one_left (abs_nonneg (avg a (fun i => spin i*f i))) hz'.le]

theorem spin_left :
    (fun i => spin i * bit i.1) = (fun i : Color => bit i.2) := by
  ext i; rw [spin,mul_right_comm,← sq,bit_sq,one_mul]

theorem spin_right :
    (fun i => spin i * bit i.2) = (fun i : Color => bit i.1) := by
  ext i; rw [spin,mul_assoc,← sq,bit_sq,mul_one]

theorem normalizer_le (hh : ∑ i, a i = 1) (hb : Balanced a K)
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ (avg a spin) z) :
    normalizer a (factor z) (interaction τ σ) ≤
      (penalty ρ z)⁻¹ + 2*(2*K/δ)^2 := by
  have hz := hc.1.trans hr'
  have h₁ := small_moment hd hz (fun i => bit i.1) hb.1 (by rw [spin_left]; exact hb.2)
  have h₂ := small_moment hd hz (fun i => bit i.2) hb.2 (by rw [spin_right]; exact hb.1)
  rw [normalize_formula,he,← constant_moments hr (by linarith) hh hc]
  have h₃ (a b : ℝ) (ha : |a| ≤ 1-δ) (hu : |b| ≤ 2*K/δ) : a*b^2 ≤ (2*K/δ)^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (by linarith [le_abs_self a])).trans
      (sq_le_sq.mpr (hu.trans (le_abs_self _)))
  linarith only [h₃ _ _ ht h₁,h₃ _ _ hs h₂]

end GraphClustering.PairCount
end
