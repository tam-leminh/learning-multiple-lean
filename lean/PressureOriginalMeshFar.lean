module

public import PressureOriginalMeshBase
public import Mathlib.Tactic.LinearCombination

/-! The finite set of noncentral fields allowed by the total degree. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m k : ℕ}
variable {ρ z w δ ω h ω₀ : ℝ}

theorem center_unique (hr : 0 < ρ) (hr' : ρ < 1)
    (hz : Center ρ ω z) (hw : Center ρ ω w) : z = w := by
  have hpos : 0 < ρ-z*w := by
    have h₁ : z*w ≤ ρ*ρ :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hz.1 hw.1 (abs_nonneg _) hr.le)
    nlinarith
  have he : (1+ρ)*(ρ-z*w)*(z-w) = 0 := by
    linear_combination (ρ+z^2)*hw.2 - (ρ+w^2)*hz.2
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))

theorem center_large (hd : 0 < δ) (hr : δ ≤ ρ) (hr' : ρ ≤ 1-δ)
    (hc : Center ρ ω z) (hw : 0 < ω₀) (hω : ω₀ < |ω|) :
    δ*ω₀/2 ≤ |artanh z| ∧ |artanh z| ≤ artanh (1-δ) := by
  have hp := hd.trans_le hr
  have hz := abs_lt.mp (show |z| < 1 by linarith [hc.1])
  have hs := abs_le.mp (hc.1.trans hr')
  constructor
  · have he : |ω| * (ρ+z^2) = (1+ρ)*|z| := by
      simpa only [abs_mul,abs_of_pos (by positivity : (0:ℝ) < ρ + z^2),
        abs_of_pos (by positivity : (0:ℝ) < 1 + ρ)] using congrArg (abs : ℝ → ℝ) hc.2
    have ht := abs_tanh_le (artanh z)
    rw [Real.tanh_artanh hz] at ht
    refine le_trans ?_ ht
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm δ]
    calc
      _ ≤ |ω| * (ρ + z^2) := mul_le_mul hω.le (by linarith [sq_nonneg z]) hd.le
        (hw.trans hω).le
      _ = (1+ρ)*|z| := he
      _ ≤ |z| * 2 := by rw [mul_comm]; gcongr; linarith
  · have hu : 1-δ < 1 := by linarith
    have h₁ := Real.artanh_le_artanh hz.1 hu hs.2
    have h₂ := Real.artanh_le_artanh (show -1 < -z by linarith [hz.2]) hu
      (show -z ≤ 1-δ by linarith [hs.1])
    have hi : artanh (-z) = -artanh z := by
      rw [← Real.artanh_tanh (-artanh z),Real.tanh_neg,Real.tanh_artanh hz]
    rw [hi] at h₂
    exact abs_le.mpr ⟨by linarith,h₁⟩

def overlapAt (l k : ℕ) := (2 * (k:ℝ) - l) / l

theorem overlapAt_le (hl : 0 < l) (hk : k ≤ l) : |overlapAt l k| ≤ 1 := by
  have hk' : (k:ℝ) ≤ l := by exact_mod_cast hk
  have h : |(l : ℝ)| = (l : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [overlapAt,abs_div,h,div_le_one (by positivity),abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]

theorem overlapAt_exists (hI : Fintype.card I = l) (g : I → Color) :
    ∃ k ∈ range (l+1), avg (emp l (hist g)) spin = overlapAt l k := by
  let k := (univ.filter fun i => spin (g i) = 1).card
  have hk : k ≤ l := by
    rw [← hI,← card_univ]
    exact card_filter_le _ _
  refine ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),?_⟩
  have hf (c : Color) : spin c = 2 * (if spin c = 1 then (1:ℝ) else 0) - 1 := by
    rcases sq_eq_one_iff.mp (spin_sq c) with hs|hs <;> norm_num [hs]
  rw [avg_emp,overlapAt]
  congr 1
  calc
    _ = ∑ i, (2 * (if spin (g i) = 1 then (1:ℝ) else 0) - 1) :=
      sum_congr rfl (fun _ _ => hf _)
    _ = _ := by rw [sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,hI,nsmul_eq_mul,mul_one]

def centerZ (ρ ω : ℝ) :=
  if hh : 0 < ρ ∧ |ω| ≤ 1 then (center_exists hh.1 hh.2).choose else 0

theorem centerZ_spec (hr : 0 < ρ) (hw : |ω| ≤ 1) : Center ρ ω (centerZ ρ ω) := by
  rw [centerZ,dite_eq_left ⟨hr,hw⟩]
  exact (center_exists hr hw).choose_spec

/-- The set depends on the total degree and model parameters alone. -/
def farCenters (ρ ω₀ : ℝ) (l : ℕ) : Finset ℝ :=
  ((range (l+1)).filter fun k => ω₀ < |overlapAt l k|).image
    fun k => artanh (centerZ ρ (overlapAt l k))

theorem farCenters_card (ρ ω₀ : ℝ) (l : ℕ) : (farCenters ρ ω₀ l).card ≤ l+1 :=
  card_image_le.trans ((card_filter_le _ _).trans_eq (card_range _))

theorem farCenters_bounds (hd : 0 < δ) (hr : δ ≤ ρ) (hr' : ρ ≤ 1-δ)
    (hw : 0 < ω₀) (hl : 0 < l) (hmem : h ∈ farCenters ρ ω₀ l) :
    δ*ω₀/2 ≤ |h| ∧ |h| ≤ artanh (1-δ) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
  obtain ⟨hk,hω⟩ := mem_filter.mp hk
  exact center_large hd hr hr' (centerZ_spec (hd.trans_le hr)
    (overlapAt_le hl (Nat.le_of_lt_succ (mem_range.mp hk)))) hw hω

theorem mem_farCenters (hr : 0 < ρ) (hr' : ρ < 1) (hl : 0 < l)
    (hI : Fintype.card I = l) (g : I → Color)
    (hc : Center ρ (avg (emp l (hist g)) spin) z)
    (hω : ω₀ < |avg (emp l (hist g)) spin|) : artanh z ∈ farCenters ρ ω₀ l := by
  obtain ⟨k,hk,he⟩ := overlapAt_exists hI g
  rw [he] at hc hω
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,hω⟩,congrArg artanh
    (center_unique hr hr' (centerZ_spec hr
      (overlapAt_le hl (Nat.le_of_lt_succ (mem_range.mp hk)))) hc)⟩

theorem far_sum (hr : 0 < ρ) (hr' : ρ < 1) (hl : 0 < l)
    (hI : Fintype.card I = l) (g : I → Color)
    (hc : Center ρ (avg (emp l (hist g)) spin) z)
    (hω : ω₀ < |avg (emp l (hist g)) spin|) :
    exp (G ρ m g (artanh z)) ≤ ∑ h ∈ farCenters ρ ω₀ l, exp (G ρ m g h) :=
  single_le_sum (f := fun h => exp (G ρ m g h)) (fun _ _ => (exp_pos _).le)
    (mem_farCenters hr hr' hl hI g hc hω)

end GraphClustering.PairCount.Original
end
