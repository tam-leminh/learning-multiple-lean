module

public import Population
public import ProfileResult

/-! A finite Gram matrix for each of the degree sums in (48). -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube

variable {ℓ : ℕ}

abbrev Vec (ℓ : ℕ) := Fin ℓ → ℝ

def gram (η : Param ℓ) (w : ℕ → ℝ) (u v : Vec ℓ) : ℝ :=
  ∑ i, ∑ j, (∑' k, w k * (posterior η k i * posterior η k j)) * (u i * v j)

theorem gram_quad (η : Param ℓ) (w : ℕ → ℝ) (u v : Vec ℓ) (x : ℝ) :
    gram η w (u + x • v) (u + x • v) =
      gram η w u u + x * (gram η w u v + gram η w v u) + x^2 * gram η w v v := by
  simp only [gram, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_symm (η : Param ℓ) (w : ℕ → ℝ) (u v : Vec ℓ) :
    gram η w u v = gram η w v u := by
  unfold gram
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [mul_comm (u i) (v j), mul_comm (posterior η _ i) (posterior η _ j)]

theorem smooth_gram {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : Param ℓ) (w : ℕ → ℝ) {u v : E → Vec ℓ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => gram η w (u y) (v y)) x := by
  unfold gram
  fun_prop

variable [NeZero ℓ] {δ R : ℝ} {η : Param ℓ}

theorem gram_hasSum (hδ : 0 < δ) (hη : InBox δ R η)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hs : Summable w) (u v : Vec ℓ) :
    HasSum (fun k => w k * (avg η u k * avg η v k)) (gram η w u v) := by
  have hp (k : ℕ) (i : Fin ℓ) : posterior η k i ≤ 1 :=
    (single_le_sum (f := posterior η k) (fun j _ => (posterior_pos hδ hη k j).le)
      (mem_univ i)).trans_eq (posterior_sum hδ hη k)
  have h (i j : Fin ℓ) : Summable (fun k => w k * (posterior η k i * posterior η k j)) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k) (mul_nonneg
      (posterior_pos hδ hη k i).le (posterior_pos hδ hη k j).le))
      (fun k => mul_le_of_le_one_right (hw k) ((mul_le_of_le_one_right
        (posterior_pos hδ hη k i).le (hp k j)).trans (hp k i))) hs
  refine (hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ =>
    ((h i j).hasSum.mul_right (u i * v j))).congr_fun ?_
  intro k
  unfold avg
  rw [sum_mul_sum]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def vertex (P : Population ℓ) := gram P.η (mass P.η)
def edge (P : Population ℓ) := gram P.η (sizeMass P.η)

theorem vertex_sum (P : Population ℓ) (u v : Vec ℓ) :
    HasSum (fun k => mass P.η k * (avg P.η u k * avg P.η v k)) (vertex P u v) := by
  obtain ⟨_,_,hd,hη,_⟩ := P.common_box P
  exact gram_hasSum hd hη (fun k => (mass_pos hd hη k).le) (mass_hasSum hη).summable u v

theorem edge_sum (P : Population ℓ) (u v : Vec ℓ) :
    HasSum (fun k => sizeMass P.η k * (avg P.η u k * avg P.η v k)) (edge P u v) := by
  obtain ⟨_,_,hd,hη,_⟩ := P.common_box P
  exact gram_hasSum hd hη (sizeMass_nonneg hd hη) (sizeMass_hasSum hd hη).summable u v

end GraphClustering.Cube
end
