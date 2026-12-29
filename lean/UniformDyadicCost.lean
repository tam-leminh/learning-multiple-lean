module

public import UniformDyadicGraph

/-! Monomial bounds for exact posterior evaluation, with no sharing
of the histogram, fitted parameters, or square roots across entries. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDyadic

open Finset
variable {n ℓ : ℕ}

private def Scales (f : ℕ → ℕ) (k : ℕ) := ∀ n, 0 < n → f n ≤ f 1 * n^k

namespace Scales
variable {f g : ℕ → ℕ} {k j : ℕ}

private theorem const (c : ℕ) : Scales (fun _ => c) 0 := fun _ _ => by simp
private theorem monomial (k : ℕ) : Scales (fun n => n^k) k := fun _ _ => by simp
private theorem linear : Scales (fun n => n) 1 := fun _ _ => by simp

private theorem mono (hf : Scales f k) (h : k ≤ j) : Scales f j := fun n hn =>
  (hf n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn h))

private theorem add (hf : Scales f k) (hg : Scales g j) :
    Scales (fun n => f n + g n) (max k j) := by
  intro n hn
  rw [Nat.add_mul]
  exact Nat.add_le_add (hf.mono (le_max_left k j) n hn) (hg.mono (le_max_right k j) n hn)

private theorem mul (hf : Scales f k) (hg : Scales g j) :
    Scales (fun n => f n * g n) (k+j) := by
  intro n hn
  rw [Nat.pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul (hf n hn) (hg n hn)

end Scales

private theorem posterior_scale (d ℓ : ℕ) : Scales (posteriorAtCost d ℓ) 8 := by
  let C := Scales.const
  let P := Scales.monomial
  have hs : Scales (stepCost d ℓ) 6 :=
    (((((C 2).mul (P 2)).add (C 1)).add (C 1)).add
      (((C (coefficient d ℓ)).mul (P 6)).mul (C 2))).add (C 1)
  exact (((P 2).add (C 1)).mul hs).add (C 1)

private theorem fitted_scale (d ℓ : ℕ) :
    Scales (fittedCost d ℓ) (2 * (2*ℓ-1) + 11) := by
  let C := Scales.const
  let e := 2 * (2*ℓ-1) + 3
  have hf : Scales (fitBound d ℓ) e := by
    exact ((C (NetFit.fitWork ℓ d 1 * 2^e)).mul (Scales.monomial e)).mono (by omega)
  exact ((posterior_scale d ℓ).mul ((hf.mul (C 2)).add (C 2))).mono (by unfold e; omega)

private theorem slot_scale (ℓ : ℕ) : Scales (graphSlotCost ℓ) 3 := by
  let C := Scales.const
  let I := Scales.linear
  have hd : Scales degreeCost 2 :=
    (I.mul (((I.mul (C (1+1))).add (C 1)).add (C 1))).add (C 1)
  have he : Scales (equalCost ℓ) 2 :=
    (((C 2).mul hd).add (C (2 * (2 * (2*ℓ) + 1)))).add (C 5)
  have hf : Scales (freqCost ℓ) 3 :=
    (((I.mul (he.add (C 1))).add (C 1)).add (((C 2).mul I).add (C 1))).add (C 1)
  exact ((C 1).add hd).add hf

theorem posteriorAtCost_poly (d ℓ : ℕ) (hn : 0 < n) :
    posteriorAtCost d ℓ n ≤ posteriorAtCost d ℓ 1 * n^8 :=
  posterior_scale d ℓ n hn

theorem fittedCost_poly (d ℓ : ℕ) (hn : 0 < n) :
    fittedCost d ℓ n ≤ fittedCost d ℓ 1 * n^(2 * (2*ℓ-1) + 11) :=
  fitted_scale d ℓ n hn

theorem graphCost_poly (d ℓ : ℕ) (hn : 0 < n) :
    graphCost d ℓ n ≤ graphCost d ℓ 1 * n^(2 * (2*ℓ-1) + 14) :=
  (fitted_scale d ℓ).mul ((slot_scale ℓ).add (Scales.const 1)) n hn

/-- All n times ℓ posterior coordinates from the adjacency array. -/
theorem graphPosterior_poly [NeZero ℓ] {d : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (∑ v : Fin n, ∑ i : Fin ℓ, (graphPosterior hd v i).ops) ≤
      ℓ * graphCost d ℓ 1 * n^(2 * (2*ℓ-1) + 15) := by
  calc
    _ ≤ ∑ _v : Fin n, ∑ _i : Fin ℓ, graphCost d ℓ 1 * n^(2 * (2*ℓ-1) + 14) :=
      sum_le_sum fun v _ => sum_le_sum fun i _ =>
        (graphPosterior_ops hd v i).trans (graphCost_poly d ℓ hn)
    _ = _ := by
      rw [pow_succ n (2 * (2*ℓ-1) + 14)]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring

end GraphClustering.UniformDyadic
