module

public import NetTangent

/-! Gradient coordinates and the correction for the two affine constraints. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


def col (η : Param ℓ) (w : ℕ → ℝ) (u : Vec ℓ) (i : Fin ℓ) :=
  gram η w u (Pi.single i 1)

omit [NeZero ℓ] in
theorem gram_columns (η : Param ℓ) (w : ℕ → ℝ) (u v : Vec ℓ) :
    gram η w u v = ∑ i, col η w u i * v i := by
  unfold col gram
  simp only [Pi.single_apply,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true,
    sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def dQ (η : Param ℓ) (e : Triple ℓ) (i : Fin ℓ) := 2 * col η (mass η) e.1 i

def dR (η : Param ℓ) (e : Triple ℓ) (i : Fin ℓ) :=
  slopeR η e * col η (sizeMass η) e.2.1 i

omit [NeZero ℓ] in
theorem linear_sum (η : Param ℓ) (e f : Triple ℓ) :
    linear η e f = (∑ i, dQ η e i * (f.1 i - e.1 i)) +
      ∑ i, dR η e i * (f.2.1 i - e.2.1 i) := by
  simp only [linear,vertexQ,edgeQ,gram_columns,mul_sum,Pi.sub_apply,dQ,dR,mul_assoc]

def pivotBound (δ R B : ℝ) := (4*(R/(1-B))*4*2) / δ

theorem pivot_pos (hδ : 0 < δ) (hR : 0 < R) (hB : B < 1) :
    0 < pivotBound δ R B := by
  unfold pivotBound
  have := sub_pos.mpr hB
  positivity

theorem Range.pivot (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e) :
    |dR η e 0 / η.1 0| ≤ pivotBound δ R B := by
  have hc := h.coercive.positive
  have hδ := h.pos
  have hw := h.weak
  have hf := h.factor_bounds he
  have hr := h.edge_bounds he
  have hcol : 0 ≤ col η (sizeMass η) e.2.1 0 ∧ col η (sizeMass η) e.2.1 0 ≤ 2 := by
    have h₀ (i : Fin ℓ) : 0 ≤ (Pi.single 0 1 : Vec ℓ) i := by
      simp [Pi.single_apply]; split <;> norm_num
    have h₁ (i : Fin ℓ) : (Pi.single 0 1 : Vec ℓ) i ≤ 1 := by
      simp [Pi.single_apply]; split <;> norm_num
    simpa [col] using gram_range hδ h.box (sizeMass_nonneg hδ h.box) (sizeMass_hasSum hδ h.box)
      he.r_nonneg he.r_le h₀ h₁
  have ha : 0 < factor η e.2.2 := lt_of_lt_of_le (by positivity) hf.1
  have hb : 0 < edgeQ η e.2.1 e.2.1 := lt_of_lt_of_le (by positivity) hr.1
  have hp := hδ.trans_le (h.box.weight 0)
  have hR := hδ.trans_le (h.mean.1.trans h.mean.2)
  have hB := sub_pos.mpr h.limit
  have hi := hcol.1
  unfold dR slopeR
  rw [abs_of_nonneg (by positivity)]
  unfold pivotBound
  apply div_le_div₀ (by positivity) _ hδ (h.box.weight _)
  gcongr
  · exact hf.2
  · exact hr.2
  · exact hcol.2

end GraphClustering.CandidateNet
end
