module

public import NetFitCost

/-! Polynomial arithmetic budget of the full fit, including every
eligibility test, tie comparison and output coordinate. For fixed
bounds and number of components no expression sharing is needed. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open Degree NetEval

private def Growth (f : ℕ → ℕ) (k : ℕ) := ∀ n, 0 < n → f n ≤ f 1 * n ^ k

namespace Growth

variable {f g : ℕ → ℕ} {k j : ℕ}

private theorem const (a : ℕ) : Growth (fun _ => a) 0 := fun n _ => by simp
private theorem id : Growth (fun n => n) 1 := fun n _ => by simp

private theorem mono (hf : Growth f k) (h : k ≤ j) : Growth f j := fun n hn =>
  (hf n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn h))

private theorem add (hf : Growth f k) (hg : Growth g j) :
    Growth (fun n => f n + g n) (max k j) := by
  intro n hn
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hf.mono (le_max_left k j)) n hn) ((hg.mono (le_max_right k j)) n hn)

private theorem mul (hf : Growth f k) (hg : Growth g j) :
    Growth (fun n => f n * g n) (k + j) := by
  intro n hn
  rw [Nat.pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul (hf n hn) (hg n hn)

private theorem pow (hf : Growth f k) (j : ℕ) :
    Growth (fun n => f n ^ j) (k*j) := by
  intro n hn
  rw [Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (hf n hn) _

end Growth

theorem fitWork_poly (ℓ d n : ℕ) (hn : 0 < n) :
    fitWork ℓ d n ≤ fitWork ℓ d 1 * n ^ (2 * (2*ℓ - 1) + 3) := by
  let C := Growth.const
  have hD : Growth (fun n => d*n) 1 := (C d).mul Growth.id
  have hM : Growth (fun n => d*(d*n)) 1 := (C d).mul hD
  have hdg : Growth (digitWork d) 1 := (((C 2).mul hM).add ((C 2).mul hD)).add (C 3)
  have hp : Growth (pointWork ℓ d) 1 :=
    (((C ℓ).mul (hdg.add (C 1))).add (C 3)).add hdg
  have hk : Growth (fun n => kernelWork (d*n) 1 (2*ℓ)) 2 :=
    ((((hD.pow 1).add (C 1)).pow 2).add (C ((2*ℓ+1)^2)))
  have hr : Growth (fun n => rowWork ℓ (d*n) 1 (2*ℓ)) 2 := (C (ℓ+1)).mul hk
  have he : Growth (entryWork ℓ d) 3 := ((C 9).mul hr).mul (hp.add (C 1))
  have hs : Growth (scoreWork ℓ d) 3 :=
    ((C (2*ℓ)).mul (((C 2).mul (he.add (C 3))).add (C 2))).add (C 1)
  have hb : Growth (boxWork ℓ d) 1 :=
    ((C ℓ).mul ((((C 4).mul hp).add ((C ℓ).mul (((C 2).mul hp).add (C 12)))).add
      (C 40))).add (C 1)
  have hc : Growth (count ℓ d) (2*ℓ-1) := by
    exact (hM.pow (2*ℓ-1)).mono (by omega)
  have hw : Growth (winnerWork ℓ d) (2*ℓ-1+3) :=
    ((hb.add ((hc.mul ((hb.add (((C 2).mul hs).add (C 5))).add (C 6))).add
      (C 1))).add (C 1)).mono (by omega)
  have ho : Growth (coordWork ℓ d) (2 * (2*ℓ - 1) + 3) :=
    ((hc.mul ((hw.add hp).add (C 2))).add (C 1)).mono (by omega)
  exact (((C (2*ℓ)).mul ho).mono (by omega : _ ≤ 2 * (2*ℓ - 1) + 3)) n hn

/-- For any fixed positive integer scale, even the real lower and upper box
bounds can be left as inputs to a single pair of expression families. -/
theorem select_certificate (ℓ : ℕ) [NeZero ℓ] {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ∃ w r : Fin ℓ → Expr (Input ℓ),
      (∀ i, basic (w i) ∧ basic (r i)) ∧
      (∑ i, ((w i).ops + (r i).ops)) ≤ fitWork ℓ d 1 * n ^ (2 * (2*ℓ - 1) + 3) ∧
      ∀ x : Data ℓ, (∀ i, (w i).safe (read x) ∧ (r i).safe (read x)) ∧
        select d n x = (fun i => (w i).eval (read x), fun i => (r i).eval (read x)) := by
  classical
  choose w hw using fun k : Fin ℓ => (select_runs hd hn k).1
  choose r hr using fun k : Fin ℓ => (select_runs hd hn k).2
  refine ⟨w,r,fun i => ⟨(hw i).1,(hr i).1⟩,?_, fun x =>
    ⟨fun i => ⟨(hw i).2.2.2 x,(hr i).2.2.2 x⟩, ?_⟩⟩
  · refine le_trans ?_ (fitWork_poly ℓ d n hn)
    calc
      _ ≤ ∑ _ : Fin ℓ, (coordWork ℓ d n + coordWork ℓ d n) := by
        exact sum_le_sum fun i _ => Nat.add_le_add (hw i).2.1 (hr i).2.1
      _ = _ := by simp [fitWork]; ring
  · exact Prod.ext (funext fun i => ((hw i).2.2.1 x).symm)
      (funext fun i => ((hr i).2.2.1 x).symm)

theorem fit_certificate (ℓ : ℕ) [NeZero ℓ] (δ R : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ w r : Fin ℓ → Expr (Input ℓ),
      (∀ i, basic (w i) ∧ basic (r i)) ∧
      (∑ i, ((w i).ops + (r i).ops)) ≤
        fitWork ℓ (scale δ R) 1 * n ^ (2 * (2*ℓ - 1) + 3) ∧
      ∀ z : Fin (2*ℓ) → ℝ, let ρ := fitInput δ R z
        (∀ i, (w i).safe ρ ∧ (r i).safe ρ) ∧
        fit δ R n z = (fun i => (w i).eval ρ, fun i => (r i).eval ρ) := by
  obtain ⟨w,r,hb,hw,hr⟩ := select_certificate ℓ (scale_pos δ R) hn
  exact ⟨w,r,hb,hw,fun z => hr (δ,R,z)⟩

end GraphClustering.NetFit
end
