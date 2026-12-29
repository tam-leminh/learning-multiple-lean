module

public import IntervalCube

/-! The scaled cube laws retain their graph law, loadings, covariance and profile. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z x y : Point i j g} {r K a u δ T δ₀ B₀ l : ℝ}


def multiplier (l : ℝ) := if 0 < l then √l else 1

theorem multiplier_pos (l : ℝ) : 0 < multiplier l := by
  unfold multiplier
  split <;> positivity

def changeLevel (P : Population ℓ) (l : ℝ) : Population ℓ :=
  { P with
    ν := multiplier l * P.ν
    strength := mul_pos (multiplier_pos l) P.strength }

def Region.pop (h : Region P a u U z r K) (l : ℝ) (x : Point i j g) :=
  changeLevel (h.base x) l

theorem Region.eta (h : Region P a u U z r K) (l : ℝ) (x : Point i j g) :
    (h.pop l x).η = P.η := rfl

theorem Region.signal (h : Region P a u U z r K) (hl : 0 < l) (x : Point i j g) :
    Reference.level (h.pop l x) = l := by
  have hh : (h.base x).AtBoundary := (h.member _ (h.inside_mem x)).boundary
  change (multiplier l * (h.base x).ν)^2 * (h.base x).Phi = l
  rw [mul_pow,mul_assoc,hh.2,mul_one,multiplier,ite_eq_left hl,sq_sqrt hl.le]

theorem Region.target (h : Region P a u U z r K) (hx : x ∈ Cube.cube z r) (l : ℝ) :
    (h.pop l x).covariance = coord x := by
  change (h.base x).covariance = _
  rw [h.base_eq hx]
  exact (h.member x hx).covariance

theorem Region.triples (h : Region P a u U z r K) (hx : x ∈ Cube.cube z r) (l : ℝ) :
    (h.pop l x).triple = triple P x := by
  change (h.base x).triple = _
  rw [h.base_eq hx,law_triple]

theorem Region.profile (h : Region P a u U z r K)
    (hx : x ∈ Cube.cube z r) (hy : y ∈ Cube.cube z r) (l : ℝ) :
    Reference.gap (h.pop l x) (h.pop l y) = cubeGap P x y := by
  rw [Reference.gap,h.triples hx,h.triples hy,h.eta,h.eta,profileDistance,dist_self,
    max_eq_right (Real.sqrt_nonneg _),cubeGap,distance]
  exact congrArg Real.sqrt (tsum_congr fun _ => (by ring))

theorem Region.loads [NeZero ℓ] (h : Region P a u U z r K)
    (hd : 0 < δ₀) (hb : InBox δ₀ T P.η) (hx : x ∈ Cube.cube z r) (l : ℝ) (k : ℕ) :
    2/3 ≤ avg (h.pop l x).η (h.pop l x).triple.1 k := by
  rw [h.triples hx,h.eta]
  calc
    _ = ∑ i, posterior P.η k i * (2/3) := by rw [← sum_mul,posterior_sum hd hb,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((h.member x hx).mean i) (posterior_pos hd hb k i).le

theorem Region.sign (h : Region P a u U z r K) (l : ℝ) (x y : Point i j g) :
    0 < (h.pop l x).τ * (h.pop l y).τ := by
  have hx : 0 < (h.pop l x).τ * P.τ := (h.member _ (h.inside_mem x)).sameSign
  have hy : 0 < (h.pop l y).τ * P.τ := (h.member _ (h.inside_mem y)).sameSign
  rcases mul_pos_iff.mp hx with hx|hx <;> rcases mul_pos_iff.mp hy with hy|hy
  · exact mul_pos hx.1 hy.1
  · exact False.elim (lt_asymm hx.2 hy.2)
  · exact False.elim (lt_asymm hx.2 hy.2)
  · exact mul_pos_of_neg_of_neg hx.1 hy.1

theorem Region.graph_bound (h : Region P a u U z r K) :
    ∃ B₀, 0 ≤ B₀ ∧ B₀ < 1 ∧ ∀ l x, (h.pop l x).B ≤ B₀ := by
  let f := fun x : Point i j g => cg P.η * interaction P x ^ 2
  have hc : ContinuousOn f (Cube.cube z r) := fun x _ =>
    (continuousAt_const.mul ((smooth_interaction P).continuousAt.pow 2)).continuousWithinAt
  obtain ⟨w,hw,hm⟩ := (show IsCompact (Cube.cube z r) from isCompact_Icc).exists_isMaxOn
    ⟨z,h.center⟩ hc
  have hf (x : Point i j g) (hx : x ∈ Cube.cube z r) :
      f x = (law P x (h.member x hx).toValid).B := (law P x (h.member x hx).toValid).graph_level
  refine ⟨max 0 (f w),le_max_left _ _,max_lt zero_lt_one ?_,fun l x => ?_⟩
  · rw [hf w hw]
    exact (h.member _ hw).boundary.1
  exact le_max_of_le_right ((hf _ (h.inside_mem x)).symm.le.trans (hm (h.inside_mem x)))

end GraphClustering.Interval
end
