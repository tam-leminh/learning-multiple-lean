module

public import CycleScaleCov

/-! From the simultaneous path inequalities (38) to the inner products in
Appendix I. The list can use a common fit while the matrices use distinct
degree fits in the different replicates. -/
@[expose] public section
noncomputable section
open Finset Matrix
open scoped RealInnerProductSpace
namespace GraphClustering.Cycle

variable {n p : ℕ}

structure ScaleData (n p : ℕ) where
  H : Path.Mat n
  G : Path.Mat n
  X : Fin n → ℝ
  U : Fin p → ℝ
  ν : ℝ
  strength : 0 ≤ ν
  symmH : H.IsSymm
  symmG : G.IsSymm
  traceH : (H^2).trace = (n:ℝ)
  traceG : (G^2).trace = (n:ℝ)

namespace ScaleData

def level (A : ScaleData n p) := signal A.H A.ν A.X A.U

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I : Type*} {K : I → Path.Mat n} {X : Path.Vec n} {S : E} {R : I → E}
  {ν lam M δ r : ℝ}

def ofMixed (h : Path.MixedBounds K X S R ν lam M δ r) (hν : 0 ≤ ν)
    (i o : I) (U : Fin p → ℝ) : ScaleData n p :=
  ⟨Path.normalized (K i), Path.normalized (K o), X, U, ν, hν, h.symm i, h.symm o,
    h.trace i, h.trace o⟩

/-- The two discrepancies refer to the same population and list profiles. -/
structure Accurate (A : ScaleData n p) (u l ε : ℝ) : Prop where
  signal : |A.level - l*u| ≤ ε
  trace : |Path.innerTrace A.H A.G - u| ≤ ε

private theorem inner_move {x y z : E} {e : ℝ} (hx : ‖x‖ = 1) (hy : ‖y-z‖ ≤ e) :
    |⟪x,y⟫ - ⟪x,z⟫| ≤ e := by
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hx,one_mul]; exact hy)

theorem accurate_of_mixed (h : Path.MixedBounds K X S R ν lam M δ r) (hν : 0 ≤ ν)
    {i o : I} {U : Fin p → ℝ} {g : E} {e ε : ℝ}
    (hs : 0 < ‖S‖) (hi : 0 < ‖R i‖) (hl : Real.sqrt lam ≤ 2)
    (hfit : ‖Path.profile (R i) - g‖ ≤ e) (ho : ‖Path.profile (R o) - Path.profile S‖ ≤ e)
    (hu : |U ⬝ᵥ U - 1| ≤ e) (he : e ≤ 1)
    (h₁ : 2 * Path.signalFactor M δ * r + 4*e ≤ ε)
    (h₂ : Path.traceFactor δ * r + 2*e ≤ ε) :
    (ofMixed h hν i o U).Accurate ⟪Path.profile S,g⟫ (Real.sqrt lam) ε := by
  have hf := Path.profile_unit _ hs
  have ha := Path.profile_unit _ hi
  have hchange := inner_move hf hfit
  constructor
  · let u := ⟪Path.profile S,Path.profile (R i)⟫
    let v := ν * Path.form (Path.normalized (K i)) X
    have hv : |v - Real.sqrt lam * u| ≤ Path.signalFactor M δ * r := h.openForm i
    have hl0 := Real.sqrt_nonneg lam
    have hu2 : |U ⬝ᵥ U| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,he]
    have ha1 : |u| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hf,ha,one_mul])
    have hA := mul_le_mul hv hu2 (abs_nonneg _) ((abs_nonneg _).trans hv)
    have hB := mul_le_mul hu ha1 (abs_nonneg _) ((abs_nonneg _).trans hu)
    rw [← abs_mul] at hA hB
    change |v * (U ⬝ᵥ U) - Real.sqrt lam * ⟪Path.profile S,g⟫| ≤ ε
    have hC : |(U ⬝ᵥ U - 1)*u + (u - ⟪Path.profile S,g⟫)| ≤ 2 * e :=
      (abs_add_le _ _).trans ((add_le_add hB hchange).trans (by linarith))
    have hD := mul_le_mul (show |Real.sqrt lam| ≤ 2 by rwa [abs_of_nonneg hl0])
      hC (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hD
    rw [show v * (U ⬝ᵥ U) - Real.sqrt lam * ⟪Path.profile S,g⟫ =
      (v-Real.sqrt lam*u)*(U ⬝ᵥ U) + Real.sqrt lam*((U ⬝ᵥ U - 1)*u +
        (u - ⟪Path.profile S,g⟫)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hA hD).trans (by linarith only [h₁]))
  · have hz := inner_move ha ho
    rw [← real_inner_comm (Path.profile (R i)) (Path.profile S)] at hz
    exact (abs_sub_le _ _ _).trans ((add_le_add (h.mixed i o)
      ((abs_sub_le _ _ _).trans (add_le_add hz hchange))).trans (by linarith only [h₂]))

end ScaleData
end GraphClustering.Cycle
end
