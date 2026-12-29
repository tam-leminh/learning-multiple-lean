module

public import CycleEigenHermite

/-! The Wick trace of order k is an eigenfunction with eigenvalue 2k.
The inverse in (65) divides each summand of the unshifted score by 2k. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle
noncomputable section

variable {σ α : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem wick_poly (P : MvPolynomial α ℝ) (e : α ↪ σ) :
    NoisePoly (fun z => wick P (z ∘ e)) :=
  NoisePoly.sum (s := P.support) (F := fun d z => P.coeff d * chaos d e z)
    fun d _ => (NoisePoly.const (P.coeff d)).mul (chaos_poly d e)

theorem ou_wick {P : MvPolynomial α ℝ} {r : ℕ} (h : P.IsHomogeneous r)
    (e : α ↪ σ) (z : σ → ℝ) :
    ou (fun x => wick P (x ∘ e)) z = r * wick P (z ∘ e) := by
  let F (d : α →₀ ℕ) (x : σ → ℝ) := P.coeff d * chaos d e x
  change ou (fun x => ∑ d ∈ P.support, F d x) z = r * ∑ d ∈ P.support, F d z
  have hf (d : α →₀ ℕ) (_ : d ∈ P.support) : NoisePoly (F d) :=
    (NoisePoly.const _).mul (chaos_poly d e)
  rw [ou_sum hf, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hr : r = ∑ i, d i := by
    rw [h.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  unfold F
  rw [ou_const_mul (chaos_poly d e), ou_chaos, hr, Nat.cast_sum]
  ring

variable {ι κ I : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [Fintype σ] [DecidableEq σ] in
theorem cycle_poly (k : ℕ) (H : Matrix ι ι ℝ) (e : ι × κ ↪ σ) :
    NoisePoly (fun z => cycle k H (noiseMatrix (z ∘ e))) := by
  change NoisePoly (fun z => wick (tracePolynomial κ H k) (z ∘ e) / cycleScale ι κ ^ k)
  simp only [div_eq_mul_inv]
  exact (wick_poly _ e).mul (NoisePoly.const _)

theorem ou_cycle (k : ℕ) (H : Matrix ι ι ℝ) (e : ι × κ ↪ σ) (z : σ → ℝ) :
    ou (fun x => cycle k H (noiseMatrix (x ∘ e))) z =
      (2 * k) * cycle k H (noiseMatrix (z ∘ e)) := by
  let P := tracePolynomial κ H k
  change ou (fun x => wick P (x ∘ e) / cycleScale ι κ ^ k) z =
    (2 * k) * (wick P (z ∘ e) / cycleScale ι κ ^ k)
  simp only [div_eq_mul_inv, mul_comm _ (cycleScale ι κ ^ k)⁻¹]
  rw [ou_const_mul (wick_poly P e), ou_wick (homogeneous_tracePolynomial κ k H)]
  push_cast
  ring

/-- The injections can select the same or different independent noise blocks. -/
def unshiftedScore (M : ℕ) (a : I → ℕ → ℝ) (H : I → Matrix ι ι ℝ)
    (e : I → (ι × κ ↪ σ)) (z : σ → ℝ) (i : I) : ℝ :=
  weightedScore M (a i) (H i) (noiseMatrix (z ∘ e i))

/-- D* from the Hermite decomposition, with both the score normalization
and the inverse eigenvalue. -/
def inverseScore (M : ℕ) (a : I → ℕ → ℝ) (H : I → Matrix ι ι ℝ)
    (e : I → (ι × κ ↪ σ)) (z : σ → ℝ) (i : I) : ℝ :=
  unshiftedScore M (fun j k => a j k / (2*k)) H e z i

/-- Γ from (65) for the unshifted scores. -/
def scoreGamma (M : ℕ) (a : I → ℕ → ℝ) (H : I → Matrix ι ι ℝ)
    (e : I → (ι × κ ↪ σ)) (i j : I) (z : σ → ℝ) : ℝ :=
  ∑ l, coordDeriv l (fun y => inverseScore M a H e y i) z *
    coordDeriv l (fun y => unshiftedScore M a H e y j) z

variable (M : ℕ) (a : I → ℕ → ℝ) (H : I → Matrix ι ι ℝ) (e : I → (ι × κ ↪ σ))

omit [Fintype σ] [DecidableEq σ] in
theorem unshiftedScore_poly (i : I) : NoisePoly (fun z => unshiftedScore M a H e z i) :=
  NoisePoly.sum (s := Icc 3 M)
    (F := fun k z => a i k / (2*k) * cycle k (H i) (noiseMatrix (z ∘ e i)))
    fun k _ => (NoisePoly.const _).mul (cycle_poly k (H i) (e i))

omit [Fintype σ] [DecidableEq σ] in
theorem inverseScore_poly (i : I) : NoisePoly (fun z => inverseScore M a H e z i) :=
  unshiftedScore_poly M (fun j k => a j k / (2*k)) H e i

theorem ou_inverseScore (i : I) (z : σ → ℝ) :
    ou (fun x => inverseScore M a H e x i) z = unshiftedScore M a H e z i := by
  let F (k : ℕ) (x : σ → ℝ) := a i k / (2*k) / (2*k) * cycle k (H i) (noiseMatrix (x ∘ e i))
  have hf (k : ℕ) (_ : k ∈ Icc 3 M) : NoisePoly (F k) :=
    (NoisePoly.const _).mul (cycle_poly k (H i) (e i))
  change ou (fun x => ∑ k ∈ Icc 3 M, F k x) z = _
  rw [ou_sum hf]
  refine sum_congr rfl fun k hk => ?_
  have hk' : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp hk).1
  unfold F
  rw [ou_const_mul (cycle_poly k (H i) (e i)), ou_cycle]
  field_simp

omit [DecidableEq σ] in
theorem measurable_unshiftedScore : Measurable (unshiftedScore M a H e) :=
  Measurable.of_eval fun i => (unshiftedScore_poly M a H e i).diff.continuous.measurable

omit [DecidableEq σ] in
theorem integrable_unshiftedScore (i : I) :
    Integrable (fun z => unshiftedScore M a H e z i) (noise σ) :=
  (unshiftedScore_poly M a H e i).integrable

theorem scoreGamma_poly (i j : I) : NoisePoly (scoreGamma M a H e i j) := by
  unfold scoreGamma
  exact NoisePoly.sum fun l _ => ((inverseScore_poly M a H e i).coord l).mul
    ((unshiftedScore_poly M a H e j).coord l)

theorem integrable_scoreGamma (i j : I) : Integrable (scoreGamma M a H e i j) (noise σ) :=
  (scoreGamma_poly M a H e i j).integrable

end
end GraphClustering.Cycle
