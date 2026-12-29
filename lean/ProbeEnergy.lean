module

public import ProbeScore

/-! Exponential tails at the block energy scale, common to (94) and (95). -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


def energyStep (L u : ℝ) := min 1 (u/(18*L^2))
def energyRate (L u : ℝ) := energyStep L u * u/2

theorem energy_pos {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    0 < energyRate L u := by unfold energyRate energyStep; positivity

theorem energy_mgf {T : Op n} (hT : Sym T) {l : E n} (hl : ‖l‖ ≤ 1)
    (hn : 0 < n) (ht : tr (T^2) ≤ 2*n) {L a r t : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hr : 0 < r) (hρ : ratio n p ≤ L)
    (hop : r^2 * ‖T‖ * L ≤ 1/4) (he : |t| = a*n*r^2) :
    (∫⁻ x, ex (t * (ratio n p * centered T l x)) ∂stdGaussian (E n)) ≤
      ex (9 * (L*a)^2 * n * r^4) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hρ' : 0 ≤ ratio n p := by unfold ratio; positivity
  have hb : |t * ratio n p| ≤ a*n*r^2*L := by
    rw [abs_mul,he,abs_of_nonneg hρ']
    gcongr
  have hc : |t * ratio n p| * ‖T‖ ≤ n/4 := by
    calc
      _ ≤ a*n*r^2*L * ‖T‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = a*n*(r^2 * ‖T‖ * L) := by ring
      _ ≤ 1*(n:ℝ)*(1/4) := by gcongr
      _ = _ := by ring
  simp only [← mul_assoc t (ratio n p)]
  refine (normalized_mgf hT l hn hc).trans (ex_mono ?_)
  have hd : 4 * tr (T^2) / (n:ℝ)^2 + ‖l‖^2 / n ≤ 9/n := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hl 2) hn'.le]
  calc
    _ ≤ (t * ratio n p)^2 * (9 / n) := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ ≤ (a*n*r^2*L)^2 * (9 / n) := by
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hb.trans (le_abs_self _))) (by positivity)
    _ = _ := by field_simp

/-- A stopped increment is either identically zero or a centered
quadratic form plus a linear form in the new column. -/
def EnergyForm (d : Trial n p) (g : StepFn n p) (r L : ℝ) (i : ℕ) :=
  ∀ s, Ready i s →
    (∀ x y, g i s (draw d.K d.X i s x y) = 0) ∨
    ∃ T : Op n, ∃ l : E n, Sym T ∧ ‖l‖ ≤ 1 ∧ tr (T^2) ≤ 2*n ∧ r^2 * ‖T‖ * L ≤ 1/4 ∧
      ∀ x y, g i s (draw d.K d.X i s x y) = ratio n p * centered T l x

theorem energy_tail (d : Trial n p) {g : StepFn n p} (hg : StepMeasurable g)
    {m : ℕ} (hn : m ≤ n) (hp : m ≤ p) {J : Finset ℕ} (hJ : J ⊆ range m)
    {L u r : ℝ} (hL : 0 < L) (hu : 0 < u) (hr : 0 < r) (hρ : ratio n p ≤ L)
    (hc : ∀ i ∈ J, EnergyForm d g r L i) :
    d.law {z | u*J.card*r^2 ≤ |∑ k ∈ J, d.value g k z|} ≤
      2 * ex (-energyRate L u*n*J.card*r^4) := by
  by_cases h : n = 0
  · simp only [h,Nat.cast_zero,mul_zero,zero_mul,ex_zero,mul_one]
    exact (prob_le_one).trans (by norm_num)
  have hn' : (0:ℝ) < n := by positivity
  let a := energyStep L u
  have ha : 0 < a := by unfold a energyStep; positivity
  refine d.block_tail hg hn hp hJ (a := 9*(L*a)^2*n*r^4)
    (t := a*n*r^2) (by positivity) ?_ ?_
  · intro t ht i hi s hs
    rcases hc i hi s hs with h|⟨T,l,hT,hl,htr,hop,h⟩
    · simp only [h,mul_zero,ex_zero,lintegral_const,measure_univ,mul_one]
      exact ex_zero ▸ ex_mono (show 0 ≤ 9*(L*a)^2*n*r^4 by positivity)
    · simp only [h,lintegral_const,measure_univ,mul_one]
      exact energy_mgf hT hl (by omega) htr hL ha.le (min_le_left _ _) hr hρ hop ht
  · have h' : 18*L^2*a ≤ u := (le_div_iff₀' (by positivity : 0 < 18*L^2)).mp
      (min_le_right _ _)
    change _ ≤ -(a*u/2)*n*J.card*r^4
    nlinarith only [mul_le_mul_of_nonneg_right h'
      (show 0 ≤ a * n * J.card * r^4 by positivity)]

end GraphClustering.Probe
end
