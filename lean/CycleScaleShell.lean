module
public import CycleScaleData

/-! Uniform bounds for the two scalar comparisons of Appendix I. -/
@[expose] public section
noncomputable section
open Finset Real
namespace GraphClustering.Cycle.ScaleData

variable {n p m j h : ℕ} {u l ε B : ℝ}

/-- u is the population overlap, l = √λ, and ε bounds both errors in (17). -/
structure Shell (j h : ℕ) (u l ε B : ℝ) : Prop where
  index : h ≤ j
  overlap : 0 ≤ u
  maxOverlap : u ≤ 1
  nonneg : 0 ≤ ε
  pos : ε ≤ l*u
  width : (4:ℝ)^h*(1-u) ≤ B
  cutoff : (4:ℝ)^j*(ε + max (l-1) 0) ≤ 1

variable {A : ScaleData n p}

theorem comparison_upper [NeZero n] (ha : A.Accurate u l ε) (hs : Shell j h u l ε B) :
    differenceVariance (4^j) (4^h) A.H A.G ≤
      cycleTime 1 j - cycleTime 1 h + (B+1) := by
  have hi : (4:ℕ)^h ≤ 4^j := Nat.pow_le_pow_right (by decide) hs.index
  have hh := differenceVariance_le A.traceH A.traceG A.symmH A.symmG hi
  rw [prefixMean_one,prefixMean_one,Nat.cast_pow,Nat.cast_ofNat] at hh
  have h1 : (4:ℝ)^h * ε ≤ 1 := by
    apply le_trans _ hs.cutoff
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hs.index)
      (le_add_of_nonneg_right (le_max_right _ _)) hs.nonneg (by positivity)
  linarith only [hh,hs.width,h1,mul_le_mul_of_nonneg_left (abs_le.mp ha.trace).1
    (show 0 ≤ (4:ℝ)^h by positivity)]

theorem mean_upper (ha : A.Accurate u l ε) (hs : Shell j h u l ε B)
    (hsep : h < j → 1/8 ≤ (4:ℝ)^h*(1-u)) :
    prefixMean (4^j) A.level ≤ cycleTime 1 h + (4 + exp 1 / 2) := by
  rw [← prefixMean_one]
  refine prefixMean_upper (by positivity) (Nat.pow_le_pow_right (by decide) hs.index)
    hs.overlap hs.maxOverlap ?_ ?_ ?_ ?_ ?_ (d := ε + max (l-1) 0)
  · intro hk
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact hsep (lt_of_not_ge fun he => hk.not_ge (Nat.pow_le_pow_right (by decide) he))
  · linarith only [hs.pos, (abs_le.mp ha.signal).1]
  · have hh := mul_le_mul_of_nonneg_right (le_max_left (l-1) 0) hs.overlap
    linarith only [hh,(abs_le.mp ha.signal).2,
      mul_le_of_le_one_right (le_max_right (l-1) 0) hs.maxOverlap]
  · exact add_nonneg hs.nonneg (le_max_right _ _)
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hs.cutoff

theorem mean_lower (ha : A.Accurate u l ε) (hs : Shell j j u l ε B)
    (hnear : (4:ℝ)^j * (ε + |1-l|) ≤ 1) :
    cycleTime 1 j - (B+1)/2 ≤ prefixMean (4^j) A.level := by
  have hlow : -1 ≤ A.level := by linarith only [hs.pos,(abs_le.mp ha.signal).1]
  have hd : 0 ≤ 1-u + (ε + |1-l|) :=
    add_nonneg (sub_nonneg.mpr hs.maxOverlap) (add_nonneg hs.nonneg (abs_nonneg _))
  have he : 1-A.level ≤ 1-u + (ε + |1-l|) := by
    have ht := mul_le_mul_of_nonneg_right (le_abs_self (1-l)) hs.overlap
    linarith only [ht,mul_le_of_le_one_right (abs_nonneg (1-l)) hs.maxOverlap,
      (abs_le.mp ha.signal).1]
  have hu := prefixMean_lower (4^j) hlow hd he
  rw [prefixMean_one,Nat.cast_pow,Nat.cast_ofNat] at hu
  linarith only [hu,hnear,hs.width]

end GraphClustering.Cycle.ScaleData
end
