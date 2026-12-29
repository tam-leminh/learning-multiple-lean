module
public import CycleScaleMean
public import CycleMeanJoint
public import PathMatrixControl

/-! Comparison variance of a candidate score minus a pure-noise prefix. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace GraphClustering.Cycle

variable {n M D : ℕ} {H G : Path.Mat n}

def throughOrder (D k : ℕ) : ℝ := if k ≤ D then 1 else 0

theorem comparison_prefix (H G : Path.Mat n) (hle : D ≤ M) :
    comparisonCov M (fun _ => 1) (throughOrder D) H G =
      prefixMean D (Path.innerTrace H G) := by
  have hf : (Icc 3 M).filter (fun k => k ≤ D) = Icc 3 D := by
    ext k
    simp only [mem_filter, mem_Icc]
    omega
  unfold comparisonCov prefixMean Path.innerTrace
  rw [← hf,sum_filter,Fintype.card_fin]
  apply sum_congr rfl
  intro k _
  by_cases h : k ≤ D <;> simp [throughOrder,h,div_eq_mul_inv,mul_comm]

theorem comparison_self [NeZero n] (hH : (H^2).trace = (n:ℝ)) (M : ℕ) :
    comparisonCov M (fun _ => 1) (fun _ => 1) H H = prefixMean M 1 := by
  simp [comparisonCov, prefixMean, ← pow_two, hH]

theorem comparison_short [NeZero n] (hG : (G^2).trace = (n:ℝ)) (hle : D ≤ M) :
    comparisonCov M (throughOrder D) (throughOrder D) G G = prefixMean D 1 := by
  have hh := comparison_prefix G G hle
  simp only [Path.innerTrace, ← pow_two, hG, div_self (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro k _
  by_cases h : k ≤ D <;> simp [throughOrder,h]

/-- (56) applied to +1 and -1 on a single replicate. -/
def differenceVariance (M D : ℕ) (H G : Path.Mat n) : ℝ :=
  comparisonCov M (fun _ => 1) (fun _ => 1) H H +
  comparisonCov M (throughOrder D) (throughOrder D) G G -
  2 * comparisonCov M (fun _ => 1) (throughOrder D) H G

theorem innerTrace_range [NeZero n] (hH : (H^2).trace = (n:ℝ)) (hG : (G^2).trace = (n:ℝ))
    (hs : H.IsSymm) (ht : G.IsSymm) : |Path.innerTrace H G| ≤ 1 := by
  have hi : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h₁ : 0 ≤ ((H+G)^2).trace := by
    rw [Path.trace_sq _ (hs.add ht)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ ((H-G)^2).trace := by
    rw [Path.trace_sq _ (hs.sub ht)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [pow_two] at hH hG
  simp only [pow_two,add_mul,mul_add,sub_mul,mul_sub,trace_add,trace_sub,
    hH,hG,trace_mul_comm G H] at h₁ h₂
  rw [Path.innerTrace,abs_div,abs_of_pos hi,div_le_iff₀ hi,abs_le]
  constructor <;> linarith

theorem differenceVariance_le [NeZero n] (hH : (H^2).trace = (n:ℝ))
    (hG : (G^2).trace = (n:ℝ)) (hs : H.IsSymm) (ht : G.IsSymm) (hle : D ≤ M) :
    differenceVariance M D H G ≤
      prefixMean M 1 - prefixMean D 1 + D*(1 - Path.innerTrace H G) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (innerTrace_range hH hG hs ht)
  rw [differenceVariance, comparison_self hH, comparison_short hG hle, comparison_prefix _ _ hle]
  linarith only [prefixMean_lower D h₁ (sub_nonneg.mpr h₂) (le_refl _)]

end GraphClustering.Cycle
end
