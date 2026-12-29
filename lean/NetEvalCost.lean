module

public import NetEvalWeights

/-! Polynomial arithmetic evaluation of the truncated profile energy.
The estimate counts a full expression tree without sharing intermediate
values, and in particular permits unary construction of the precision. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval

open Degree

variable {ℓ n J k : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ}

variable [NeZero ℓ]

private theorem moment_checked (s : Fin ℓ → Slot ℓ) (w : Param ℓ → ℕ → ℝ)
    (hw : ∀ k, Checked input (Ready n J) (fun x : Sample ℓ => w x.1 k)
      (18*rowWork ℓ n J k)) :
    Checked input (Ready n J)
      (fun x : Sample ℓ => ∑ k ∈ range n,
        w x.1 k * approxAvg n J x.1 (fun i => input x (s i)) k ^ 2)
      (65*totalWork ℓ n J) := by
  have h (k) (hk : k < n) :
      Checked input (Ready n J) (fun x : Sample ℓ =>
        w x.1 k * approxAvg n J x.1 (fun i => input x (s i)) k ^ 2)
        (64*avgWork ℓ n J n) := by
    refine ((hw k).mul ((approxAvg_checked n J k s).pow 2)).mono ?_
    have := work_bounds ℓ n J k
    have := avgWork_mono ℓ n J hk.le
    omega
  refine (Checked.sum_range n (fun (x : Sample ℓ) k =>
    w x.1 k * approxAvg n J x.1 (fun i => input x (s i)) k ^ 2) h).mono ?_
  have := work_bounds ℓ n J n
  have hh : 1 ≤ avgWork ℓ n J n := by omega
  unfold totalWork
  nlinarith

theorem vertex_checked (ℓ n J : ℕ) [NeZero ℓ] :
    Checked input (Ready n J) (fun x : Sample ℓ => vertex n J x.1 x.2.1)
      (65*totalWork ℓ n J) :=
  moment_checked Slot.q (approxMass n J) (fun k =>
    (approxMass_checked ℓ n J k).mono (by omega))

theorem endpoint_checked (ℓ n J : ℕ) [NeZero ℓ] :
    Checked input (Ready n J) (fun x : Sample ℓ => endpoint n J x.1 x.2.2.1)
      (65*totalWork ℓ n J) :=
  moment_checked Slot.r (approxSizeMass n J) (fun k => approxSizeMass_checked ℓ n J k)

theorem energy_checked (ℓ n J : ℕ) [NeZero ℓ] :
    Checked input (EnergyReady n J)
      (fun x : Sample ℓ => energy n J x.1 x.2) (256*totalWork ℓ n J) := by
  have hsq : Checked input (Ready n J) (fun x : Sample ℓ => x.2.2.2^2) 5 :=
    (Checked.var input (.interaction)).pow 2
  have ht (x : Sample ℓ) (hx : EnergyReady n J x) := hx.1
  have hden := (Checked.one input).sub ((cg_checked ℓ n J).mul hsq)
  have hnum := ((mean_checked ℓ n J).mul hsq).mul ((endpoint_checked ℓ n J).pow 2)
  have hquot := (hnum.restrict ht).div (hden.restrict ht) (fun _ hx => hx.2)
  refine (((vertex_checked ℓ n J).restrict ht).add hquot).mono ?_
  have := work_bounds ℓ n J n
  have ha : avgWork ℓ n J n ≤ totalWork ℓ n J :=
    Nat.le_mul_of_pos_left _ (by omega : 0 < n+1)
  omega

private theorem kernelWork_poly (hJ : 0 < J) (hk : k ≤ n) :
    kernelWork n J k ≤ 5 * (n+1)^(2*J) := by
  have h : n^J ≤ (n+1)^J := Nat.pow_le_pow_left (Nat.le_succ n) _
  have h' := Nat.le_self_pow hJ.ne' (n+1)
  have hp : n^J+1 ≤ 2*(n+1)^J := by omega
  have hs : k+1 ≤ (n+1)^J := by omega
  rw [Nat.mul_comm 2, pow_mul]
  exact (Nat.add_le_add (Nat.pow_le_pow_left hp 2)
    (Nat.pow_le_pow_left hs 2)).trans_eq (by ring)

/-- An explicit polynomial bound for a posterior in the degree table. -/
theorem posterior_checked (i : Fin ℓ) (hJ : 0 < J) (hk : k ≤ n) :
    Checked input (Ready n J)
      (fun x : Sample ℓ => approxPosterior n J x.1 k i)
      (90*(ℓ+1)*(n+1)^(2*J)) := by
  refine (approxPosterior_checked n J k i).mono ?_
  unfold rowWork
  exact (Nat.mul_le_mul_left 18 (Nat.mul_le_mul_left (ℓ+1) (kernelWork_poly hJ hk))).trans_eq
    (by ring)

/-- Precision J gives a polynomial of degree 2J+1 in the size n. -/
theorem energy_poly (ℓ n : ℕ) [NeZero ℓ] (hJ : 0 < J) :
    Checked input (EnergyReady n J)
      (fun x : Sample ℓ => energy n J x.1 x.2)
      (1280*(ℓ+1)^2*(n+1)^(2*J+1)) := by
  refine (energy_checked ℓ n J).mono ?_
  unfold totalWork avgWork rowWork
  exact (Nat.mul_le_mul_left 256 (Nat.mul_le_mul_left (n+1) (Nat.mul_le_mul_left (ℓ+1)
    (Nat.mul_le_mul_left (ℓ+1) (kernelWork_poly hJ (le_refl n)))))).trans_eq (by ring)

theorem approx_checked (ℓ n : ℕ) [NeZero ℓ] :
    Checked input (EnergyReady n 4)
      (fun x : Sample ℓ => approx n x.1 x.2)
      (1280*(ℓ+1)^2*(n+1)^9) := energy_poly ℓ n (by decide : 0 < 4)

theorem approx_computes (ℓ n : ℕ) [NeZero ℓ] :
    Computes input (fun x : Sample ℓ => approx n x.1 x.2)
      (1280*(ℓ+1)^2*(n+1)^9) true :=
  (approx_checked ℓ n).computes

end GraphClustering.NetEval
end
