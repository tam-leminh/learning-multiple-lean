module

public import CycleMeanScore
public import CycleSmoothDeriv

/-! Polynomial functions of finitely many noise entries. This records the
regularity and moment facts for all the derivatives used in (65). -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped ENNReal
namespace GraphClustering.Cycle
noncomputable section

variable {σ : Type*}

/-- The algebra of real polynomials in the coordinate projections. -/
inductive NoisePoly : ((σ → ℝ) → ℝ) → Prop
  | const (c : ℝ) : NoisePoly (fun _ => c)
  | proj (i : σ) : NoisePoly (fun z => z i)
  | add {f g} : NoisePoly f → NoisePoly g → NoisePoly (fun z => f z + g z)
  | mul {f g} : NoisePoly f → NoisePoly g → NoisePoly (fun z => f z * g z)

namespace NoisePoly
variable {f g : (σ → ℝ) → ℝ} {α : Type*}

theorem pow (hf : NoisePoly f) (n : ℕ) : NoisePoly (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {s : Finset α} {F : α → (σ → ℝ) → ℝ} (h : ∀ i ∈ s, NoisePoly (F i)) :
    NoisePoly (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod {s : Finset α} {F : α → (σ → ℝ) → ℝ} (h : ∀ i ∈ s, NoisePoly (F i)) :
    NoisePoly (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem hermite (n : ℕ) (i : σ) : NoisePoly (fun z => He n (z i)) := by
  unfold He
  induction Polynomial.hermite n using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial k a =>
    simp only [aeval_monomial]
    exact (const _).mul ((proj i).pow k)

variable [Fintype σ]

theorem diff (hf : NoisePoly f) : Differentiable ℝ f := by
  induction hf with
  | const c => exact differentiable_const _
  | proj i => exact differentiable_apply _
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg

theorem memLp (hf : NoisePoly f) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp f p (noise σ) := by
  let _ : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance
  induction hf generalizing p with
  | const c => exact memLp_const _
  | proj i =>
    exact (memLp_id_gaussianReal' p hp).comp_measurePreserving
      (measurePreserving_eval (fun _ : σ => gaussianReal 0 1) i)
  | add _ _ hf hg => exact (hf p hp).add (hg p hp)
  | mul _ _ hf hg =>
    have h : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
    have : ENNReal.HolderTriple (2 * p) (2 * p) p := by
      constructor
      rw [← two_mul, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by simp)),
        ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
    exact (hf _ h).fun_mul (hg _ h)

theorem integrable (hf : NoisePoly f) : Integrable f (noise σ) :=
  memLp_one_iff_integrable.mp (hf.memLp 1 (by simp))

variable [DecidableEq σ]

theorem coordMul (hf : NoisePoly f) (hg : NoisePoly g) (i : σ) :
    coordDeriv i (fun z => f z * g z) =
      fun z => f z * coordDeriv i g z + g z * coordDeriv i f z := by
  funext z
  unfold coordDeriv
  rw [fderiv_fun_mul (hf.diff z) (hg.diff z)]
  simp

theorem coord (hf : NoisePoly f) (i : σ) : NoisePoly (coordDeriv i f) := by
  induction hf with
  | const c =>
    have he : coordDeriv i (fun _ => c) = fun _ => 0 := by
      funext z
      simp [coordDeriv]
    rw [he]
    exact const _
  | proj j =>
    have he : coordDeriv i (fun z : σ → ℝ => z j) = fun _ => (Pi.single i 1 : σ → ℝ) j := by
      funext z
      exact congrArg (fun L : (σ → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j).hasFDerivAt.fderiv
    rw [he]
    exact const _
  | @add f g hf hg ih jh =>
    have he : coordDeriv i (fun z => f z + g z) =
        fun z => coordDeriv i f z + coordDeriv i g z := by
      funext z
      unfold coordDeriv
      rw [fderiv_fun_add (hf.diff z) (hg.diff z)]
      rfl
    rw [he]
    exact ih.add jh
  | mul hf hg ih jh =>
    rw [hf.coordMul hg]
    exact (hf.mul jh).add (hg.mul ih)

end NoisePoly
end
end GraphClustering.Cycle
