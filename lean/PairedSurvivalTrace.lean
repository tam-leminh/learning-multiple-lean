module

public import ShortGaussianComparison
public import ReplicateRegular

/-! Comparison covariance on the shared harmonic grid. Prefix weights
truncate at the shorter of the two paths. After the separating scale, a
geometric tail controls the remaining covariance. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.Replicate.Paired

open Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
  GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical ProbabilityTheory

variable {m n p J j M : ℕ} {A : Bool → Fin m → Op n} {x : Bool → Fin m → Spike n p}
  {B C d a b L K T : ℝ}


abbrev Slot (J : ℕ) := Bool × Fin (J+1)

def array (J : ℕ) (h : ∀ b r, Sym (A b r)) (x : Bool → Fin m → Spike n p)
    (i : Slot J × Fin m) : Coordinate (Fin n) (Fin p) :=
  coord (h i.1.1 i.2) (x i.1.1 i.2) (throughOrder (4^i.1.2.val))

/-- Separation of the two matrices is required in each replicate. -/
def Separated (A : Bool → Fin m → Op n) (j : ℕ) (d : ℝ) :=
  ∀ r, 0 ≤ Path.innerTrace (entries (A true r)) (entries (A false r)) ∧
    d ≤ (4:ℝ)^j * (1-Path.innerTrace (entries (A true r)) (entries (A false r)))

theorem tail {H : ℕ} {r : ℝ} (hd : 0 < d) (hH : 0 < H) (hle : H ≤ M)
    (hr : 0 ≤ r) (hsep : d ≤ (H:ℝ)*(1-r)) :
    prefixMean M r ≤ prefixMean H 1 + 1/(2*d) := by
  have hr' : r < 1 := by
    by_contra! hh
    exact hd.not_ge (hsep.trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hh)))
  have hs : prefixMean H r ≤ prefixMean H 1 :=
    sum_le_sum fun k _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hr hr'.le _) (by positivity)
  let S := Icc 3 M \ Icc 3 H
  have hg := hasSum_geometric_of_lt_one hr hr'
  have ht : (∑ k ∈ S, r ^ k) ≤ (1-r)⁻¹ :=
    (hg.summable.sum_le_tsum S (fun k _ => pow_nonneg hr k)).trans_eq hg.tsum_eq
  have he : prefixMean M r - prefixMean H r ≤ 1/(2*d) := by
    unfold prefixMean
    rw [← sum_sdiff_eq_sub (show Icc 3 H ⊆ Icc 3 M from Icc_subset_Icc_right hle)]
    calc
      _ ≤ ∑ k ∈ S, r^k / (2*(H:ℝ)) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
        have hkH : H ≤ k := by simp only [mem_Icc] at hk hk'; omega
        exact div_le_div_of_nonneg_left (pow_nonneg hr _) (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hkH) (by norm_num))
      _ ≤ (1-r)⁻¹ / (2*(H:ℝ)) := by
        simp only [div_eq_mul_inv,← sum_mul]
        exact mul_le_mul_of_nonneg_right ht (by positivity)
      _ ≤ 1/(2*d) := by
        rw [← one_div, div_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hsep])
  linarith only [hs,he]

theorem mixed_prefix (H G : Path.Mat n) {u w : ℕ} (hu : 4^u ≤ M) :
    comparisonCov M (throughOrder (4^u)) (throughOrder (4^w)) H G =
      prefixMean (4^min u w) (Path.innerTrace H G) := by
  have ht : 4^min u w = min (4^u) (4^w) :=
    (show Monotone (fun a : ℕ => (4:ℕ)^a) from
      fun _ _ h => Nat.pow_le_pow_right (by decide) h).map_min
  rw [ht,← comparison_prefix H G ((min_le_left _ _).trans hu)]
  apply sum_congr rfl
  intro k _
  by_cases h : k ≤ 4^u <;> by_cases h' : k ≤ 4^w <;>
    simp [throughOrder,h,h',le_min_iff]

variable (h : ∀ b r, Sym (A b r)) (x : Bool → Fin m → Spike n p)

theorem same_cov [NeZero n] (ht : ∀ b r, tr ((A b r)^2) = n) (b : Bool) (i k : Fin (J+1)) :
    cov[fun z => GaussianPath.compare (4^J) (array J h x) z (b,i),
      fun z => GaussianPath.compare (4^J) (array J h x) z (b,k);
      Cycle.noise (ShortGaussian.Source m n (4^J))] =
      (min (time m i) (time m k) : ℝ≥0) := by
  rw [ShortGaussian.compare_cov,← time_min]
  have he (r : Fin m) : ((entries (A b r))^2).trace = (n:ℝ) := by
    rw [trace_entries_pow,ht]
  have hi : 4^i.val ≤ 4^J := Nat.pow_le_pow_right (by decide) (by omega)
  refine Eq.trans (b := ∑ _ : Fin m, prefixMean (4^min i.val k.val) 1) ?_ ?_
  · exact sum_congr rfl fun r _ => comparison_min (he r) hi
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem cross_cov (hd : 0 < d) (hs : Separated A j d) (i k : Fin (J+1))
    (hi : j < i.val) (hk : j < k.val) :
    cov[fun z => GaussianPath.compare (4^J) (array J h x) z (true,i),
      fun z => GaussianPath.compare (4^J) (array J h x) z (false,k);
      Cycle.noise (ShortGaussian.Source m n (4^J))] ≤
      (time m j:ℝ) + m*(1/(2*d)) := by
  rw [ShortGaussian.compare_cov]
  refine le_trans (sum_le_sum (g := fun _ => prefixMean (4^j) 1 + 1/(2*d)) ?_) ?_
  · intro r _
    change comparisonCov (4^J) (throughOrder (4^i.val)) (throughOrder (4^k.val))
      (entries (A true r)) (entries (A false r)) ≤ _
    rw [mixed_prefix _ _ (Nat.pow_le_pow_right (by decide) (by omega))]
    refine tail hd (by positivity) (Nat.pow_le_pow_right (by decide) (by omega)) (hs r).1 ?_
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (hs r).2
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,time_eq]
    exact le_rfl

end GraphClustering.Replicate.Paired
end
