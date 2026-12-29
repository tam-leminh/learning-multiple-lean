module

public import CycleEigenPoly
public import CycleIBP

/-! Appendix P, Step 5. The positive Ornstein–Uhlenbeck operator on Wick
polynomials. An injection of coordinates allows an arbitrary number of
independent noise blocks, and repeated use of any block. -/

@[expose] public section
open Polynomial Finset
namespace GraphClustering.Cycle
noncomputable section

variable {σ α : Type*} [Fintype σ] [DecidableEq σ]

/-- Positive sign convention, ⟨z, ∇⟩ − Δ. -/
def ou (f : (σ → ℝ) → ℝ) (z : σ → ℝ) : ℝ :=
  ∑ i, (z i * coordDeriv i f z - coordDeriv i (coordDeriv i f) z)

theorem coordDeriv_sum_noisePoly {s : Finset α} {f : α → (σ → ℝ) → ℝ}
    (hf : ∀ i ∈ s, NoisePoly (f i)) (j : σ) :
    coordDeriv j (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, coordDeriv j (f i) z := by
  funext z
  unfold coordDeriv
  rw [fderiv_fun_sum (fun i hi => (hf i hi).diff z), _root_.sum_apply]

theorem ou_sum {s : Finset α} {f : α → (σ → ℝ) → ℝ}
    (hf : ∀ i ∈ s, NoisePoly (f i)) (z : σ → ℝ) :
    ou (fun x => ∑ i ∈ s, f i x) z = ∑ i ∈ s, ou (f i) z := by
  unfold ou
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [coordDeriv_sum_noisePoly hf j, coordDeriv_sum_noisePoly
    (fun i hi => (hf i hi).coord j) j, sum_sub_distrib, mul_sum]

theorem coordDeriv_const_mul_noisePoly {f : (σ → ℝ) → ℝ} (hf : NoisePoly f)
    (c : ℝ) (j : σ) :
    coordDeriv j (fun z => c * f z) = fun z => c * coordDeriv j f z := by
  rw [(NoisePoly.const c).coordMul hf]
  funext z
  simp [coordDeriv]

theorem ou_const_mul {f : (σ → ℝ) → ℝ} (hf : NoisePoly f) (c : ℝ) (z : σ → ℝ) :
    ou (fun x => c * f x) z = c * ou f z := by
  unfold ou
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coordDeriv_const_mul_noisePoly hf, coordDeriv_const_mul_noisePoly (hf.coord j)]
  ring

theorem hasDerivAt_He (n : ℕ) (x : ℝ) :
    HasDerivAt (He n) (n * He (n - 1) x) x := by
  change HasDerivAt (fun y => He n y) _ _
  simpa only [He, derivative_hermite, map_mul, map_natCast] using
    (hermite n).hasDerivAt_aeval x

theorem hasDerivAt_He_recurrence (n : ℕ) (x : ℝ) :
    HasDerivAt (He n) (x * He n x - He (n + 1) x) x := by
  change HasDerivAt (fun y => He n y) _ _
  simpa only [He, hermite_succ, map_sub, map_mul, aeval_X, sub_sub_cancel] using
    (hermite n).hasDerivAt_aeval x

private theorem coord_slice {f : (σ → ℝ) → ℝ} (hf : NoisePoly f) (j : σ)
    (z : σ → ℝ) {v : ℝ}
    (h : HasDerivAt (fun t => f (Function.update z j t)) v (z j)) :
    coordDeriv j f z = v := by
  simpa only [Function.update_eq_self] using (hasDerivAt_coord hf.diff j z (z j)).unique h

variable [Fintype α]

/-- A single Hermite chaos product, evaluated on the coordinates selected by e. -/
def chaos (d : α → ℕ) (e : α ↪ σ) (z : σ → ℝ) := ∏ i, He (d i) (z (e i))

omit [Fintype σ] [DecidableEq σ] in
theorem chaos_poly (d : α → ℕ) (e : α ↪ σ) : NoisePoly (chaos d e) :=
  NoisePoly.prod (F := fun i z => He (d i) (z (e i))) fun i _ => NoisePoly.hermite (d i) (e i)

private theorem coord_chaos_outside (d : α → ℕ) (e : α ↪ σ) (j : σ)
    (hj : j ∉ univ.image e) :
    coordDeriv j (chaos d e) = fun _ => 0 := by
  funext z
  apply coord_slice (chaos_poly d e)
  have he : (fun t => chaos d e (Function.update z j t)) = fun _ => chaos d e z := by
    funext t
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (show e i ≠ j from fun h => hj (mem_image.mpr ⟨i, hi, h⟩))]
  rw [he]
  exact hasDerivAt_const _ _

variable [DecidableEq α]

omit [Fintype σ] in
private theorem chaos_slice (d : α → ℕ) (e : α ↪ σ) (i : α) (z : σ → ℝ) :
    (fun t => chaos d e (Function.update z (e i) t)) =
      fun t => He (d i) t * ∏ j ∈ univ.erase i, He (d j) (z (e j)) := by
  funext t
  unfold chaos
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (e.injective.ne (mem_erase.mp hj).1)]

theorem coordDeriv_chaos (d : α → ℕ) (e : α ↪ σ) (i : α) :
    coordDeriv (e i) (chaos d e) =
      fun z => d i * He (d i - 1) (z (e i)) * ∏ j ∈ univ.erase i, He (d j) (z (e j)) := by
  funext z
  apply coord_slice (chaos_poly d e)
  rw [chaos_slice]
  exact (hasDerivAt_He _ _).mul_const _

private theorem ou_chaos_at (d : α → ℕ) (e : α ↪ σ) (i : α) (z : σ → ℝ) :
    z (e i) * coordDeriv (e i) (chaos d e) z -
      coordDeriv (e i) (coordDeriv (e i) (chaos d e)) z = d i * chaos d e z := by
  let b := ∏ j ∈ univ.erase i, He (d j) (z (e j))
  have h : coordDeriv (e i) (coordDeriv (e i) (chaos d e)) z =
      d i * (z (e i) * He (d i - 1) (z (e i)) - He (d i - 1 + 1) (z (e i))) * b := by
    apply coord_slice ((chaos_poly d e).coord (e i))
    have he : (fun t => coordDeriv (e i) (chaos d e) (Function.update z (e i) t)) =
        fun t => d i * He (d i - 1) t * b := by
      funext t
      simp only [coordDeriv_chaos, Function.update_self]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (e.injective.ne (mem_erase.mp hj).1)]
    rw [he]
    exact ((hasDerivAt_He_recurrence _ _).const_mul _).mul_const _
  rw [h, coordDeriv_chaos, chaos, ← mul_prod_erase _ _ (mem_univ i)]
  dsimp [b]
  cases d i with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one]; ring

omit [DecidableEq α] in
theorem ou_chaos (d : α → ℕ) (e : α ↪ σ) (z : σ → ℝ) :
    ou (chaos d e) z = (∑ i, (d i : ℝ)) * chaos d e z := by
  classical
  unfold ou
  rw [← sum_subset (subset_univ (univ.image e)), sum_image e.injective.injOn, sum_mul]
  · exact sum_congr rfl fun i _ => ou_chaos_at d e i z
  · intro j _ hj
    rw [coord_chaos_outside d e j hj]
    simp [coordDeriv]

end
end GraphClustering.Cycle
