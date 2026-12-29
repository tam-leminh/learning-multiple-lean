module

public import PairMesh

/-! Uniform Gaussian sums for the deterministic mesh. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}
variable {w : ℝ}
variable {u A c b : ℝ}


def halfCost (δ : ℝ) := exp (2*δ) * (1-exp (-δ))⁻¹

theorem halfCost_pos (hd : 0 < δ) : 0 < halfCost δ := by
  have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  exact mul_pos (exp_pos _) (inv_pos.mpr (sub_pos.mpr h))

theorem gaussian_side {s : Finset ℕ} (f : ℕ → ℕ) (hf : Set.InjOn f ↑s)
    (h : ∀ j ∈ s, (f j:ℝ)-2 ≤ (u-j)^2)
    (hd : 0 < δ) (hc : δ ≤ c) :
    ∑ j ∈ s, exp (-c*(u-j)^2) ≤ halfCost δ := by
  have ht := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hp := (exp_pos (-δ)).le
  have h₁ := (summable_geometric_of_lt_one hp ht).sum_le_tsum (s.image f)
    (fun i _ => pow_nonneg hp i)
  rw [tsum_geometric_of_lt_one hp ht,sum_image hf] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (exp_pos (2*δ)).le)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (u-j)),
    mul_le_mul_of_nonneg_left (h j hj) hd.le]

theorem gaussian_sum (s : Finset ℕ) (hu : 0 ≤ u) (hd : 0 < δ) (hc : δ ≤ c) :
    ∑ j ∈ s, exp (-c*(u-j)^2) ≤ 2*halfCost δ := by
  let k := ⌊u⌋₊
  have hk₁ : (k:ℝ) ≤ u := Nat.floor_le hu
  have hk₂ : u < k+1 := Nat.lt_floor_add_one _
  rw [← sum_filter_add_sum_filter_not s (fun j => j ≤ k),two_mul]
  apply add_le_add
  · refine gaussian_side (fun j => k-j) ?_ ?_ hd hc
    · intro i hi j hj h
      simp only [mem_coe,mem_filter] at hi hj
      dsimp at h
      omega
    · intro j hj
      rw [Nat.cast_sub (mem_filter.mp hj).2]
      nlinarith [sq_nonneg (u-j-1/2)]
  · refine gaussian_side (fun j => j-k) ?_ ?_ hd hc
    · intro i hi j hj h
      simp only [mem_coe,mem_filter] at hi hj
      dsimp at h
      omega
    · intro j hj
      rw [Nat.cast_sub (le_of_not_ge (mem_filter.mp hj).2)]
      nlinarith [sq_nonneg (u-j+1/2)]

theorem gaussian_mesh_sum (hn : 0 < n) (hb : 0 ≤ b) (hA : 0 < A)
    (hd : 0 < δ) (hc : δ ≤ c*A^2) (s : Finset ℕ) :
    ∑ j ∈ s, exp (w-c*n*(b-A*node n j)^2) ≤ exp w * (2*halfCost δ) := by
  have ht := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have hu : 0 ≤ b*√n/A := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gaussian_sum s hu hd hc) (exp_pos w).le)
  rw [mul_sum]
  refine sum_le_sum fun j _ => le_of_eq ?_
  rw [← exp_add,node]
  congr 1
  have h : (n:ℝ)*(b-A*((j:ℝ)/√n))^2 = A^2*(b*√n/A-j)^2 := by
    nth_rw 1 [← ht]
    rw [← mul_pow,← mul_pow]
    congr 1
    field_simp
  linarith only [congrArg (fun t : ℝ => c*t) h]

theorem mesh_bound (hn : 0 < n) (hr : 0 ≤ ρ) (hb : 0 ≤ b) (hA : 0 < A)
    (hd : 0 < δ) (hc : δ ≤ c*A^2) (f : ℝ → ℝ)
    (hf : ∀ x, |x| ≤ ρ → f x ≤ exp (w-c*n*(b-A*|x|)^2)) :
    meshSum ρ n f ≤ 4*halfCost δ * exp w := by
  have h := gaussian_mesh_sum (w := w) hn hb hA hd hc (mesh ρ n)
  rw [meshSum]
  simp only [symmetricEval,sum_add_distrib]
  refine (add_le_add (b := exp w * (2*halfCost δ)) (d := exp w * (2*halfCost δ))
    (le_trans ?_ h) (le_trans ?_ h)).trans_eq (by ring)
  · refine sum_le_sum fun j hj => ?_
    simpa only [abs_of_nonneg (node_nonneg n j)] using
      hf (node n j) (by rw [abs_of_nonneg (node_nonneg _ _)]; exact node_le hn hr hj)
  · refine sum_le_sum fun j hj => ?_
    simpa only [abs_neg,abs_of_nonneg (node_nonneg n j)] using
      hf (-node n j) (by rw [abs_neg,abs_of_nonneg (node_nonneg _ _)]; exact node_le hn hr hj)

end GraphClustering.PairCount
end
