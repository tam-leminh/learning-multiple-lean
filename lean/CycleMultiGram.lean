module

public import CycleMultiScore

/-! The shared-replicate comparison variance in (56) is a sum of squares,
including for a signed combination with vanishing variance. -/

@[expose] public section
open Finset Matrix
namespace GraphClustering.Cycle.Multi
noncomputable section

variable {I R ι κ : Type*} [Fintype I] [Fintype R] [DecidableEq R]
  [Fintype ι]

private theorem gram_nonneg (s : I → R) (x : I → ℝ) :
    0 ≤ ∑ i, ∑ j, if s i = s j then x i * x j else 0 := by
  have he : (∑ r, (∑ i, if s i = r then x i else 0)^2) =
      ∑ i, ∑ j, if s i = s j then x i * x j else 0 := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single (s i)]
    · simp [eq_comm, mul_comm]
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  rw [← he]
  exact sum_nonneg fun _ _ => sq_nonneg _

def tensor (H : Matrix ι ι ℝ) {k : ℕ} (w : Fin k → ι × ι) : ℝ :=
  ∏ u, H (w u).1 (w u).2

private theorem trace_power (H : Matrix ι ι ℝ) {G : Matrix ι ι ℝ}
    (hG : G.IsSymm) (k : ℕ) :
    (trace (H*G))^k = ∑ w : Fin k → ι × ι, tensor H w * tensor G w := by
  have ht : trace (H*G) = ∑ a : ι × ι, H a.1 a.2 * G a.1 a.2 := by
    rw [Fintype.sum_prod_type, trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [hG.apply]
  rw [ht]
  have hm := Fintype.prod_sum (κ := fun _ : Fin k => ι × ι)
    (fun _ a => H a.1 a.2 * G a.1 a.2)
  simpa only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib, tensor] using hm

def comparisonVar (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) : ℝ :=
  replicateForm s b (fun i j => Coordinate.comparison M (A i) (A j))

theorem comparisonVar_nonneg (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) :
    0 ≤ comparisonVar M A s b := by
  let x (k : ℕ) (w : Fin k → ι × ι) (i : I) :=
    b i * (A i).c k * tensor (A i).H w
  have he : comparisonVar M A s b =
      ∑ k ∈ Icc 3 M, ∑ w : Fin k → ι × ι,
        (∑ i, ∑ j, if s i = s j then x k w i * x k w j else 0) /
        (2 * k * (Fintype.card ι : ℝ)^k) := by
    simp only [sum_div]
    conv_rhs =>
      arg 2; ext k
      rw [sum_comm]
      arg 2; ext i
      rw [sum_comm]
    conv_rhs =>
      rw [sum_comm]
      arg 2; ext i
      rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hs : s i = s j
    · simp only [hs, ite_true, Coordinate.comparison, comparisonCov, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [div_pow, trace_power _ (A j).symm]
      simp only [sum_div, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      unfold x
      ring
    · simp [hs]
  rw [he]
  exact sum_nonneg fun k _ => sum_nonneg fun w _ =>
    div_nonneg (gram_nonneg s (x k w)) (by positivity)

end
end GraphClustering.Cycle.Multi
