module

public import EmpiricalTail

/-! Centred moments, degree sums and sign sums from common empirical counts. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Path
open scoped ENNReal
variable {i j : Fin n} {P : Population ℓ} {k : ℕ}
open ProbabilityTheory
variable {K ε : ℝ}
open GraphClustering.Pressure
variable {p q : ℕ → ℝ} {d : Fin n → ℕ} {w : Fin n → ℝ}


theorem close_mono (hp : Close d w p ε) {a : ℝ} (ha : ε ≤ a) :
    Close d w p a := fun S => (hp S).trans ha

theorem close_abs (hp : Close d w p ε) {f : ℕ → ℝ} (hf : ∀ k, |f k| ≤ Pressure.scale k)
    {a : ℝ} (ha : HasSum (fun k => p k*f k) a) :
    |∑ i, w i*f (d i)-n*a| ≤ ε := by
  have hu := hp.apply (M := 1) zero_le_one (f := f) (fun k => by rw [one_mul]; exact hf k) ha
  have hv := hp.apply (M := 1) zero_le_one (f := fun k => -f k)
    (fun k => by rw [abs_neg,one_mul]; exact hf k) (a := -a)
    (by simpa only [mul_neg] using ha.neg)
  simp only [mul_neg,sum_neg_distrib] at hv
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem centered_close (h : Close d w (fun k => p k*q k) ε)
    (h₀ : Close d (fun _ => 1) p ε) (hq : ∀ k, |q k| ≤ 8) :
    Close d (fun i => w i-q (d i)) (fun _ => 0) (9*ε) := by
  intro S
  have hh (k : ℕ) : slice d (fun i => w i-q (d i)) k =
      slice d w k - n*(p k*q k) - q k * (slice d (fun _ => 1) k - n*p k) := by
    rw [show slice d (fun i => w i-q (d i)) k =
      slice d w k - q k*slice d (fun _ => 1) k by
      simp only [slice,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by by_cases he : d i = k <;> simp [he]]
    ring
  have ht := add_le_add (h S) (mul_le_mul_of_nonneg_left (h₀ S) (by norm_num : (0:ℝ) ≤ 8))
  refine le_trans ?_ (ht.trans_eq (by ring))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [hh,mul_zero,sub_zero,mul_left_comm (8:ℝ),← mul_add]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_)
    (zero_le_one.trans (scale_ge k).1)
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hq k) (abs_nonneg _))

theorem degree_sum (h : Close d (fun _ => 1) (mass P.η) ε) :
    |(size d:ℝ)-n*P.D| ≤ ε := by
  have hh := close_abs h (f := fun k => (k:ℝ))
    (fun k => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (scale_ge k).2.1)
    (a := P.D) (by rw [← P.mean_eq]; exact (mass_first_hasSum _).congr_fun fun _ => mul_comm _ _)
  simpa only [size_cast,one_mul] using hh

theorem signed_degree (h : Close d w (fun _ => 0) ε) :
    |∑ i, (d i:ℝ)*w i| ≤ ε := by
  have hh := close_abs h (f := fun k => (k:ℝ))
    (fun k => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (scale_ge k).2.1)
    (a := 0) (by simp)
  simpa only [mul_zero,sub_zero,mul_comm (w _)] using hh

theorem signed_total (h : Close d w (fun _ => 0) ε) : |∑ i, w i| ≤ ε := by
  simpa only [mul_one,mul_zero,sub_zero] using close_abs h (f := fun _ => 1)
    (fun k => by rw [abs_one]; exact (scale_ge k).1) (a := 0) (by simp)

end GraphClustering.Empirical
end
