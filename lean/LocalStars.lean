module

public import LocalStarsCompare

/-! The Poisson law of external degrees for a fixed finite set of
vertices. Transposing the array of independent incidences gives an
independent binomial count at each vertex. -/

@[expose] public section
noncomputable section

open Finset Filter Topology GraphClustering.Degree

namespace GraphClustering.LocalLaw

private def rowMass (N : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  ∑ v : Fin N → Bool, (∏ j, coin p (v j)) *
    if (∑ j, if v j then (1 : ℕ) else 0) = d then 1 else 0

section Polynomial
open Polynomial

private theorem row_binomial (N : ℕ) (p : ℝ) (d : ℕ) :
    rowMass N p d = (N.choose d : ℝ) * p ^ d * (1 - p) ^ (N - d) := by
  let f (b : Bool) : ℝ[X] := C (coin p b) * X ^ (if b then 1 else 0 : ℕ)
  have hgen :
      (∑ v : Fin N → Bool, C (∏ j, coin p (v j)) * X ^ (∑ j, if v j then (1:ℕ) else 0)) =
        (C p * X + C (1-p)) ^ N := by
    calc
      _ = ∑ v : Fin N → Bool, ∏ j, f (v j) := by
        simp only [f, map_prod, prod_mul_distrib, prod_pow_eq_pow_sum]
      _ = _ := by
        rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun _ => f)]
        simp [f, coin]
  have he : ((C p * X + C (1-p)) ^ N).coeff d =
      (N.choose d : ℝ) * p ^ d * (1 - p) ^ (N - d) := by
    rw [add_pow, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, mul_pow, ← C_eq_natCast, ← C_pow, coeff_mul_C, coeff_C_mul_X_pow]
    rw [sum_eq_single d]
    · simp only [ite_true]
      ring
    · intro _ _ h
      simp [h.symm]
    · intro h
      rw [Nat.choose_eq_zero_of_lt (not_lt.mp (mt mem_range.mpr h))]
      simp
  rw [← he, ← hgen]
  simp only [rowMass, finsetSum_coeff, coeff_C_mul, coeff_X_pow, eq_comm (a := d)]

end Polynomial

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem independentProb_eq (n : ℕ) (y : V → ℝ) (d : V → ℕ) :
    independentProb n y d =
    ∏ i, rowMass (n - Fintype.card V) (y i / n) (d i) := by
  let N := n - Fintype.card V
  let f (i : V) (w : Fin N → Bool) :=
    (∏ j, coin (y i / n) (w j)) * if (∑ j, if w j then (1:ℕ) else 0) = d i then 1 else 0
  change _ = ∏ i, ∑ w, f i w
  rw [Fintype.prod_sum (κ := fun _ : V => Fin N → Bool) f]
  unfold independentProb
  apply Fintype.sum_equiv (Equiv.piComm fun _ : Fin N => fun _ : V => Bool)
  intro u
  change _ = ∏ i, f i (fun j => u j i)
  unfold f independentStar
  rw [prod_mul_distrib, Finset.prod_comm, Fintype.prod_ite_zero]
  simp only [prod_const_one]
  rfl

private theorem row_poisson {y : ℝ} (hy : 0 ≤ y) (c d : ℕ) :
    Tendsto (fun n : ℕ => rowMass (n - c) (y / n) d) atTop (𝓝 (phi y d)) := by
  let m (n : ℕ) := n - c + 1
  let z (n : ℕ) := y / n * (m n : ℝ)
  have hm : Tendsto m atTop atTop := (tendsto_add_atTop_nat 1).comp (tendsto_sub_atTop_nat c)
  have hm' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  have hz : Tendsto z atTop (𝓝 y) := by
    have hz' := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
      (y * (1 - (c : ℝ)))).const_add y
    rw [add_zero] at hz'
    refine hz'.congr' ?_
    filter_upwards [eventually_ge_atTop c, eventually_gt_atTop (0 : ℕ)] with n hc hn
    unfold z m
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hc]
    field_simp
    ring
  have hp : Tendsto (fun n => phi (z n) d) atTop (𝓝 (phi y d)) := by
    have hc : Continuous (fun t => phi t d) := by unfold phi; fun_prop
    exact (hc.tendsto y).comp hz
  have herr : Tendsto (fun n : ℕ => rowMass (n - c) (y / n) d - phi (z n) d)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hm'.const_div_atTop (biasConst (y + 1) d))
    filter_upwards [hm.eventually (eventually_gt_atTop d),
        hm'.eventually (eventually_ge_atTop (y + 1)),
        hz.eventually (ge_mem_nhds (show y < y + 1 by linarith))] with n hd hmn hzn
    have hmn' : 0 < m n := Nat.succ_pos _
    have he : z n / (m n : ℝ) = y / n := mul_div_cancel_right₀ _ (by positivity)
    have hb := binomial_bias hmn' hd (show 0 ≤ z n by unfold z; positivity) hzn hmn
    rw [he, show m n - 1 = n - c by simp [m]] at hb
    rw [Real.norm_eq_abs, row_binomial]
    exact hb
  simpa only [sub_add_cancel, zero_add] using herr.add hp

/-- For finitely many vertices with their labels fixed, the joint law of
the external degree counts converges to the product of Poisson laws. -/
theorem starProb_tendsto {ℓ : ℕ} [NeZero ℓ] {η : Param ℓ} {δ R τ : ℝ}
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (x : V → Label ℓ) (d : V → ℕ) :
    Tendsto (fun n => starProb n η τ x d) atTop (𝓝 (∏ i, phi (η.2 (x i).1) (d i))) := by
  have hp := tendsto_finsetProd univ fun i _ =>
    row_poisson (hδ.le.trans (hη.rate (x i).1)) (Fintype.card V) (d i)
  simpa only [independentProb_eq, sub_add_cancel, zero_add] using
    (starProb_comparison hδ hη ht x d).add hp

end GraphClustering.LocalLaw
end
