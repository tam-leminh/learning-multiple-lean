module

public import LoadCurve
public import LoadInflatedBase
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Sum

/-! Uniform derivative control for the three-point finite expansion. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open scoped ContDiff

variable {ℓ n : ℕ} {r u L : ℝ} {a : ℝ → Cell ℓ}

abbrev Types (ℓ n : ℕ) := Fin n → Fin ℓ
abbrev Atoms (n : ℕ) := Fin n → Fin 3

def active (v : Fin 3 → ℝ) (j : Fin 3) := if j = 0 then 1 else v j

def coeffs (v : Fin n → Fin 3 → ℝ) (b : Atoms n) : ℝ := ∏ i, active (v i) (b i)

def array (a : Cell ℓ) (x : Types ℓ n) : Fin n → Fin 3 → ℝ := fun i => a (x i)

/-- A single constant controlling the first three derivatives relative
to the gap between a cell probability and its inflated value. -/
def Scaled (a : ℝ → Cell ℓ) (r u L : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-2*r) (2*r), ∀ i j, ∀ k : ℕ, k ≤ 3 →
    |iteratedDeriv k (fun z => a z i j) t| ≤ (u - a t i j)*L/8

theorem Cells.scaled (h : Cells r u a) : ∃ L : ℝ, 1 ≤ L ∧ Scaled a r u L := by
  have he : ∀ᶠ L : ℝ in atTop, ∀ i j, ∀ k : Fin 4, ∀ t ∈ Set.Icc (-2*r) (2*r),
      8 * |iteratedDeriv k (fun z => a z i j) t| / (u - a t i j) ≤ L := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    let f (t : ℝ) := 8 * |iteratedDeriv k (fun z => a z i j) t| / (u - a t i j)
    have hcont : ContinuousOn f (Set.Icc (-2*r) (2*r)) := by
      intro t ht
      have hc := h.smooth t ht i j
      have hder : ContinuousAt (fun z => |iteratedDeriv k (fun z => a z i j) z|) t := by
        simp_rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact (hc.continuousAt_iteratedFDeriv (by simp)).norm
      exact ((continuousAt_const.mul hder).div (continuousAt_const.sub hc.continuousAt)
        (sub_pos.mpr (h.small t ht i j)).ne').continuousWithinAt
    obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    filter_upwards [eventually_ge_atTop C] with L hL t ht
    exact le_trans (hC (Set.mem_image_of_mem f ht)) hL
  obtain ⟨L,hL,h'⟩ := ((eventually_ge_atTop 1).and he).exists
  refine ⟨L,hL,fun t ht i j k hk => ?_⟩
  have h₁ := (div_le_iff₀ (sub_pos.mpr (h.small t ht i j))).mp (h' i j ⟨k,by omega⟩ t ht)
  dsimp only at h₁
  linarith only [h₁]

theorem Cells.root_lip (h : Cells r u a) :
    ∃ K : ℝ, 0 < K ∧ ∀ i j, ∀ s ∈ Set.Icc (-2*r) (2*r), ∀ t ∈ Set.Icc (-2*r) (2*r),
      |√(a s i j) - √(a t i j)| ≤ K * |s-t| := by
  have he : ∀ᶠ K : ℝ in atTop, ∀ i j, ∀ s ∈ Set.Icc (-2*r) (2*r),
      ∀ t ∈ Set.Icc (-2*r) (2*r), |√(a s i j) - √(a t i j)| ≤ K * |s-t| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : ContDiffOn ℝ ∞ (fun t => √(a t i j)) (Set.Icc (-2*r) (2*r)) :=
      fun t ht => ((h.smooth t ht i j).sqrt (h.pos t ht i j).ne').contDiffWithinAt
    obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
    filter_upwards [eventually_ge_atTop (K:ℝ)] with D hD s hs t ht
    have hd := hK.dist_le_mul s hs t ht
    simp only [Real.dist_eq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hD (abs_nonneg _))
  exact ((eventually_gt_atTop 0).and he).exists

private theorem scaled_mul {f g : ℝ → ℝ} {t B : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hf : ContDiffAt ℝ ∞ f t) (hg : ContDiffAt ℝ ∞ g t)
    (hp : 0 ≤ f t) (hs : f t ≤ u)
    (hd : ∀ k : ℕ, k ≤ 3 → |iteratedDeriv k f t| ≤ (u-f t)*L/8)
    (hb : ∀ k : ℕ, k ≤ 3 → |iteratedDeriv k g t| ≤ B*L^k)
    (k : ℕ) (hk : k ≤ 3) : |iteratedDeriv k (fun z => f z * g z) t| ≤ u*B*L^k := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hu := sub_nonneg.mpr hs
  let T := (u-f t)*B*L^k/8
  have hT : 0 ≤ T := by unfold T; positivity
  rw [iteratedDeriv_fun_mul (hf.of_le (by simp)) (hg.of_le (by simp))]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range (k+1), ((k.choose i:ℝ)*T + if i = 0 then f t*B*L^k else 0) := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases hi0 : i = 0
      · subst i
        rw [ite_eq_left rfl,iteratedDeriv_zero,abs_of_nonneg hp,Nat.choose_zero_right,
          Nat.cast_one,one_mul,one_mul,tsub_zero,mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hb k hk) hp).trans (le_add_of_nonneg_left hT)
      rw [ite_eq_right hi0,add_zero]
      apply (mul_le_mul (mul_le_mul_of_nonneg_left (hd i (hi'.trans hk)) (Nat.cast_nonneg _))
        (hb (k-i) (by omega)) (abs_nonneg _) (by positivity)).trans
      calc
        _ = k.choose i * ((u-f t)*B/8) * L^(k-i+1) := by rw [pow_succ]; ring
        _ ≤ k.choose i * ((u-f t)*B/8) * L^k := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity)
        _ = _ := by unfold T; ring
    _ = (2:ℝ)^k * T + f t*B*L^k := by
      rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      simp
    _ ≤ 8 * T + f t*B*L^k := by
      have h2 : (2:ℝ)^k ≤ 8 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans_eq
        (by norm_num)
      exact add_le_add_left (mul_le_mul_of_nonneg_right h2 hT) _
    _ = _ := by unfold T; ring

private theorem smooth_factor (h : Cells r u a) {t : ℝ} (ht : t ∈ Set.Icc (-2*r) (2*r))
    (i : Fin ℓ) (j : Fin 3) : ContDiffAt ℝ ∞ (fun z => active (a z i) j) t := by
  by_cases hj : j = 0
  · simp [active,hj,contDiffAt_const]
  · simpa only [active,ite_eq_right hj] using (show ContDiffAt ℝ ∞
      (fun z => a z i j) t from h.smooth t ht i j)

theorem Cells.smooth_coeffs (h : Cells r u a) {t : ℝ} (ht : t ∈ Set.Icc (-2*r) (2*r))
    (x : Types ℓ n) (b : Atoms n) :
    ContDiffAt ℝ ∞ (fun z => coeffs (array (a z) x) b) t :=
  contDiffAt_prod fun i _ => smooth_factor h ht (x i) (b i)

theorem coeffs_inflated_nonneg (hu : 1/3 ≤ u) (hu' : u ≤ 1/2) (b : Atoms n) :
    0 ≤ coeffs (fun _ => inflated u) b := by
  refine prod_nonneg fun i _ => ?_
  unfold active
  split
  · exact zero_le_one
  · exact inflated_nonneg hu hu' _

theorem Cells.deriv_bound (h : Cells r u a) (hu : 1/3 ≤ u) (hu' : u ≤ 1/2)
    (hL : 1 ≤ L) (hS : Scaled a r u L) {t : ℝ} (ht : t ∈ Set.Icc (-2*r) (2*r))
    (x : Types ℓ n) (b : Atoms n) (k : ℕ) (hk : k ≤ 3) :
    |iteratedDeriv k (fun z => coeffs (array (a z) x) b) t| ≤
      coeffs (fun _ => inflated u) b * L^3 := by
  suffices hh : ∀ s : Finset (Fin n), ∀ j : ℕ, j ≤ 3 →
      |iteratedDeriv j (fun z => ∏ i ∈ s, active (a z (x i)) (b i)) t| ≤
        (∏ i ∈ s, active (inflated u) (b i))*L^j from
    (hh univ k hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk)
      (coeffs_inflated_nonneg hu hu' _))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro j hj
    have hL0 : 0 < L := zero_lt_one.trans_le hL
    cases j
    · simp
    · simp [iteratedDeriv_const, pow_nonneg hL0.le]
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    by_cases hb : b i = 0
    · simpa only [show ∀ v, active v (b i) = 1 by simp [active,hb],one_mul] using ih
    have ha : ∀ v, active v (b i) = v (b i) := fun _ => ite_eq_right hb
    have he : inflated u (b i) = u := by generalize b i = m at hb ⊢; fin_cases m <;> simp_all [inflated]
    simp only [ha,he]
    refine scaled_mul hL (prod_nonneg ?_) (h.smooth t ht _ _) (contDiffAt_prod
      fun j _ => smooth_factor h ht (x j) (b j)) (h.pos t ht _ _).le (h.small t ht _ _).le
      (hS t ht _ _) ih
    intro j _
    unfold active
    split
    · exact zero_le_one
    · exact inflated_nonneg hu hu' _

end GraphClustering.LoadingPath
end

