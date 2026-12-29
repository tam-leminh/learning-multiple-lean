module

public import BrownianBelowInterval
public import BrownianBelowStop

/-! Split survival at the halfway index. The final gap is either large,
or the independent second increment must hit a short interval whose location
is determined by the first half. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.BrownianBelow

open Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {v : ℕ → ℝ≥0} {l n : ℕ} {c C : ℝ}


def width (c : ℝ) := √(2*π*c)/8

theorem width_pos (hc : 0 < c) : 0 < width c := by unfold width; positivity

theorem Grid.half_width (hv : Grid v l c C) (hn : n ≤ l) (hn' : 0 < n) :
    0 < variance v (n/2) n ∧
      4 * (width c * size n) ≤ √(2 * π * variance v (n/2) n) := by
  have hc := hv.positive
  have he := hv.variance_eq (Nat.div_le_self n 2) hn
  have ht := hv.lower (Nat.div_le_self n 2) hn
  have hsmall : ((n/2:ℕ):ℝ) < n := by exact_mod_cast (by omega : n/2 < n)
  constructor
  · rw [← NNReal.coe_pos,he]
    exact (mul_pos hc (sub_pos.mpr hsmall)).trans_le ht
  · have hlarge : (n:ℝ) + 1 + 4 * ((n/2:ℕ):ℝ) ≤ 4 * n :=
      by exact_mod_cast (by omega : n + 1 + 4 * (n/2) ≤ 4 * n)
    apply Real.le_sqrt_of_sq_le
    rw [width,size,mul_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),he]
    have hl : c * (n+1) / 4 ≤ (v n:ℝ) - v (n/2) := by
      linarith only [ht,mul_le_mul_of_nonneg_left hlarge hc.le]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*π by positivity)]

theorem Grid.half_split (hv : Grid v l c C) (h : IsPreBrownianReal W P)
    (b A : ℝ) (hn : n ≤ l) (hn' : 0 < n) :
    P.real (below W v b A n) ≤ P.real (below W v b A (n/2))/4 +
      D W v P b A n / (width c * size n) := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  let m := n/2
  let d := width c * size n
  let Y := record W v m
  let Z := W (v n) - W (v m)
  let a := fun x : Fin (m+1) → ℝ => reserve b A n - d - x (Fin.last m)
  let R := {ω | Y ω ∈ region m b A ∧ Z ω ∈ Set.Icc (a (Y ω)) (a (Y ω) + d)}
  let T := {ω | d ≤ BrownianBelow.gap W v b A n ω}
  have hd : 0 < d := mul_pos (width_pos hv.positive) (size_pos n)
  have hm : m ≤ n := Nat.div_le_self n 2
  have hR : P.real R ≤ P.real (below W v b A m)/4 := by
    rw [below_eq]
    have ha : Measurable a := measurable_const.sub (measurable_pi_apply _)
    obtain ⟨hT,hs⟩ := hv.half_width hn hn'
    exact independent_interval (record_meas h v m) (h.hasLaw_sub _ _) (hv.indep h hm hn)
      (region_meas m b A) ha hd.le hT hs
  have hT : P.real T ≤ D W v P b A n / d := by
    rw [le_div_iff₀ hd,mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (gap_nonneg hn'))
      (integrable_gap h v b A n) d
  have hcov : below W v b A n ⊆ R ∪ T := by
    intro ω hω
    by_cases ht : d ≤ BrownianBelow.gap W v b A n ω
    · exact Or.inr ht
    rw [BrownianBelow.gap,Set.indicator_of_mem hω] at ht
    have hy : W (v n) ω ≤ reserve b A n :=
      (hω n (mem_Icc.mpr ⟨hn',le_rfl⟩)).trans (le_add_of_nonneg_right (root_nonneg n))
    have hr := below_mono hm hω
    rw [below_eq] at hr
    refine Or.inl ⟨hr,?_⟩
    change reserve b A n - d - W (v m) ω ≤ W (v n) ω - W (v m) ω ∧
      W (v n) ω - W (v m) ω ≤ reserve b A n - d - W (v m) ω + d
    constructor <;> linarith only [hy,ht]
  exact (measureReal_mono hcov).trans ((measureReal_union_le R T).trans (add_le_add hR hT))

theorem Grid.Q_half (hv : Grid v l c C) (h : IsPreBrownianReal W P)
    (b A : ℝ) (hn : n ≤ l) (hn' : 0 < n) :
    Q W v P b A n ≤ Q W v P b A (n/2)/2 + D W v P b A n / width c := by
  have hs := size_pos n
  have hp : 0 ≤ P.real (below W v b A (n/2)) := measureReal_nonneg
  have he : size n * (D W v P b A n / (width c * size n)) = D W v P b A n / width c := by
    field_simp
  have ht := mul_le_mul_of_nonneg_left (hv.half_split h b A hn hn') hs.le
  rw [mul_add,he] at ht
  unfold Q
  linarith only [ht,mul_le_mul_of_nonneg_right (size_half n) hp]

end GraphClustering.BrownianBelow
end
