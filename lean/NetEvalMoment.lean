module

public import NetEvalPosterior
public import PathDegreeTail

/-! The n-term sums for the two conditional second moments. We bound the
arithmetic error against the true degree law and charge degrees beyond
the finite cutoff to the uniform tail from Appendix N. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval

open Degree

variable {ℓ n J k : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ}

theorem square_error {x y U : ℝ} (hx : 0 ≤ x) (hx' : x ≤ U) (hy : 0 ≤ y) (hy' : y ≤ U) :
    |x^2-y^2| ≤ 2*U*|x-y| := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hy), two_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add hx' hy') (abs_nonneg _)

private theorem summand_error {w a x y ε U : ℝ} (hε : 0 ≤ ε)
    (hw : 0 ≤ w) (ha : Within ε a w) (hx : 0 ≤ x) (hx' : x ≤ U)
    (hy : 0 ≤ y) (hy' : y ≤ U) (he : Close ε x y) :
    |a * x^2 - w * (y*y)| ≤ w * (3*ε*U^2) := by
  have hU := hx.trans hx'
  have hs := (square_error hx hx' hy hy').trans
    (mul_le_mul_of_nonneg_left (he.abs_sub hε hx' hy') (by positivity))
  rw [← sq]
  refine (abs_sub_le _ (w*x^2) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_sq, abs_mul, abs_of_nonneg hw]
  refine (add_le_add (mul_le_mul ha.abs_sub (pow_le_pow_left₀ hx hx' 2)
    (sq_nonneg _) (mul_nonneg hε hw)) (mul_le_mul_of_nonneg_left hs hw)).trans_eq ?_
  ring

private theorem cutoff_lt (hn : 0 < n) : Path.degreeCutoff n < n := by
  apply (Nat.floor_lt (Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn))).mpr
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_lt
    (sub_lt_self _ zero_lt_one)

variable [NeZero ℓ] {v : Fin ℓ → ℝ} {U : ℝ}

private theorem moment_error {w a : ℕ → ℝ} {F : ℝ}
    (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n) (hR : R < (n:ℝ)) (hJ : 0 < J)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, v i ≤ U)
    (ha : ∀ k, 0 ≤ a k) (he : ∀ k, Within (err n J R) (a k) (w k))
    (hw : HasSum w 1) (hF : HasSum (fun k => w k * (avg η v k * avg η v k)) F)
    (ht : (∑' k, if Path.degreeCutoff n < k then w k else 0) ≤ 1/(n:ℝ)^J) :
    let S := ∑ k ∈ range n, a k * approxAvg n J η v k ^ 2
    0 ≤ S ∧ S ≤ U^2 ∧ |S - F| ≤ (3*err n J R + 1/(n:ℝ)^J)*U^2 := by
  let b (k : ℕ) := if k < n then a k * approxAvg n J η v k ^ 2 else 0
  let t (k : ℕ) := if Path.degreeCutoff n < k then w k else 0
  have hwp (k) : 0 ≤ w k := (ha k).trans (he k).upper
  have htp (k) : 0 ≤ t k := by unfold t; split <;> first | exact hwp _ | exact le_rfl
  have hts : Summable t := Summable.of_nonneg_of_le htp
    (fun k => by unfold t; split <;> first | exact le_rfl | exact hwp _) hw.summable
  have hb : HasSum b (∑ k ∈ range n, a k * approxAvg n J η v k ^ 2) := by
    have hs : HasSum b (∑ k ∈ range n, b k) := hasSum_sum_of_ne_finset_zero
      (fun k hk => ite_eq_right (mt mem_range.mpr hk))
    rw [sum_congr rfl (show ∀ k ∈ range n, b k = a k * approxAvg n J η v k ^ 2 from
      fun k hk => ite_eq_left (mem_range.mp hk))] at hs
    exact hs

  have hε := err_nonneg n J R
  refine ⟨sum_nonneg (fun k _ => mul_nonneg (ha k) (sq_nonneg _)),?_,?_⟩
  · refine (hasSum_le (fun k => ?_) hb (hw.mul_right (U^2))).trans_eq (one_mul _)
    unfold b
    split
    · obtain ⟨hp,hq,_⟩ := approxAvg_bounds hδ hη hR hJ hv hu k
      exact mul_le_mul (he k).upper (pow_le_pow_left₀ hp hq 2) (sq_nonneg _) (hwp k)
    · exact mul_nonneg (hwp k) (sq_nonneg _)
  · have hsum := (hw.mul_right (3*err n J R*U^2)).add
      (hts.hasSum.mul_right (U^2))
    rw [← Real.norm_eq_abs]
    refine ((hb.sub hF).norm_le_of_bounded hsum ?_).trans ?_
    · intro k
      change ‖b k - w k * (avg η v k * avg η v k)‖ ≤
        w k * (3*err n J R*U^2) + t k * U^2
      rw [Real.norm_eq_abs]
      have hy := avg_nonneg hδ hη hv k
      have hy' := avg_le hδ hη hu k
      unfold b
      split
      · obtain ⟨hp,hq,hs⟩ := approxAvg_bounds hδ hη hR hJ hv hu k
        exact (summand_error hε (hwp k) (he k) hp hq hy hy' hs).trans
          (le_add_of_nonneg_right (mul_nonneg (htp k) (sq_nonneg _)))
      · rename_i hk
        have htk : t k = w k := ite_eq_left ((cutoff_lt hn).trans_le (le_of_not_gt hk))
        rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (hwp k) (mul_nonneg hy hy)), htk, ← sq]
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' 2) (hwp k)).trans ?_
        exact le_add_of_nonneg_left (mul_nonneg (hwp k) (by positivity))
    · rw [one_mul, add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) _

theorem vertex_bounds (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e)
    (hn : 0 < n) (hR : R < (n:ℝ)) (hJ : 0 < J)
    (ht : (∑' k, if Path.degreeCutoff n < k then mass η k else 0) ≤ 1/(n:ℝ)^J) :
    0 ≤ vertex n J η e.1 ∧ vertex n J η e.1 ≤ 16 ∧
    |vertex n J η e.1 - vertexProduct η e e| ≤
      (3*err n J R + 1/(n:ℝ)^J)*16 := by
  have h (k) := approxMass_bounds hδ hη hR hJ k
  simpa only [show (4:ℝ)^2 = 16 by norm_num, vertex] using
    moment_error hδ hη hn hR hJ he.q_nonneg he.q_le
      (fun k => (h k).1.le) (fun k => (h k).2)
      (mass_hasSum hη) (vertexProduct_bounds hδ hη he he).1 ht

theorem endpoint_bounds (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e)
    (hn : 0 < n) (hR : R < (n:ℝ)) (hJ : 0 < J)
    (ht : (∑' k, if Path.degreeCutoff n < k then sizeMass η k else 0) ≤ 1/(n:ℝ)^J) :
    0 ≤ endpoint n J η e.2.1 ∧ endpoint n J η e.2.1 ≤ 4 ∧
    |endpoint n J η e.2.1 - endpointProduct η e e| ≤
      (3*err n J R + 1/(n:ℝ)^J)*4 := by
  have h (k) := approxSizeMass_bounds hδ hη hR hJ k
  simpa only [show (2:ℝ)^2 = 4 by norm_num, endpoint] using
    moment_error hδ hη hn hR hJ he.r_nonneg he.r_le
      (fun k => (h k).1) (fun k => (h k).2)
      (sizeMass_hasSum hδ hη) (endpointProduct_bounds hδ hη he he).1 ht

end GraphClustering.NetEval
end
