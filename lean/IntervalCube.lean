module

public import IntervalFamily
public import Lemma20

/-! One fixed prior on the original covariance coordinates, before rescaling the strengths. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z x y : Point i j g} {r K a u δ T δ₀ B₀ l : ℝ}


structure Region (P : Population ℓ) (a u : ℝ) (U : Set (Coords ℓ))
    (z : Point i j g) (r K : ℝ) : Prop where
  low : 0 < a
  high : u < 1
  radius : 0 < r
  volume : 0 < K
  member : ∀ x ∈ Cube.cube z r, Member P a u U x
  mass : ∀ x ∈ Cube.cube z r, ∀ t ε : ℝ, 0 < t → 0 < ε →
    (uniform z r).real {y | distance P y x ≤ t ∧ |y Cube.first - x Cube.first| ≤ ε} ≤
      K * t ^ dimension ℓ g * min 1 (ε/t)

theorem region [NeZero ℓ] (hij : i < j) (g : Given) (ha : 0 < a)
    (ha' : a < |P.τ|) (hu : |P.τ| < u) (hu' : u < 1)
    (hb : P.B < 1) (hU : U ∈ 𝓝 (independent P)) :
    ∃ z : Point i j g, ∃ r K, Region P a u U z r K := by
  obtain ⟨_,z,r,K,hr,hK,_,hm,hv⟩ := lemma20 P hij g ha ha' hu hu' hb hU
  exact ⟨z,r,K,ha,hu',hr,hK,hm,hv⟩

theorem in_cube (z : Point i j g) (r : ℝ) :
    ∀ᵐ x ∂uniform z r, x ∈ Cube.cube z r :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

def coord (x : Point i j g) := x Cube.first

def cubeGap (P : Population ℓ) (x y : Point i j g) := distance P y x

def stripCost (i j : Fin ℓ) (g : Given) (r : ℝ) :=
  (1/r)^Fintype.card (Index i j g) * (2*r)^Fintype.card (Index i j g) / (2*r)

theorem coord_bound (hr : 0 < r) (hx : x ∈ Cube.cube z r) {ε : ℝ} (he : 0 < ε) :
    (uniform z r).real (strip coord x ε) ≤ stripCost i j g r * ε := by
  refine le_trans (uniform_strip hr (le_refl 1) Cube.first (y := x)
    (show 0 < 2*r by positivity) he _ ?_) ?_
  · intro y hy
    refine ⟨?_,hy.1⟩
    rw [one_mul,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    have h1 : |x k - z k| ≤ r := mem_box.mp hx k
    have h2 : |y k - z k| ≤ r := mem_box.mp hy.2 k
    constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by unfold stripCost; ring)

def cubeCost (i j : Fin ℓ) (g : Given) (r K : ℝ) := max K (stripCost i j g r)

theorem Region.prior (h : Region P a u U z r K) :
    Prior (uniform z r) coord (cubeGap P) (dimension ℓ g) (cubeCost i j g r K) := by
  refine ⟨h.volume.trans_le (le_max_left _ _),measurable_pi_apply Cube.first,?_,?_⟩
  · filter_upwards [in_cube z r] with x hx
    exact fun _ he _ => (coord_bound h.radius hx he).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
  filter_upwards [in_cube z r] with x hx
  intro t ε ht _ he _
  refine (h.mass x hx t ε ht he).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (by positivity)

theorem Region.center (h : Region P a u U z r K) : z ∈ Cube.cube z r := by
  apply mem_box.mpr
  intro k
  simpa using h.radius.le

def inside (z : Point i j g) (r : ℝ) (x : Point i j g) :=
  if x ∈ Cube.cube z r then x else z

theorem Region.inside_mem (h : Region P a u U z r K) (x : Point i j g) :
    inside z r x ∈ Cube.cube z r := by
  unfold inside
  split
  · assumption
  · exact h.center

def Region.base (h : Region P a u U z r K) (x : Point i j g) :=
  law P (inside z r x) (h.member _ (h.inside_mem x)).toValid

theorem Region.base_eq (h : Region P a u U z r K) (hx : x ∈ Cube.cube z r) :
    h.base x = law P x (h.member x hx).toValid := by
  unfold base
  congr 1
  exact ite_eq_left hx

end GraphClustering.Interval
end
