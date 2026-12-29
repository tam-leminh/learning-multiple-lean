module

public import CubeLocal

/-! Appendix O, Lean Lemma 20. The same quadratic equation constructs all eight
families, with the unknown supplied values allowed to vary independently. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given}

/-- The conclusions for one point. The neighbourhood uses the cell
probabilities, interaction and strength, since the degree law is fixed. -/
structure Member (P : Population ℓ) (l u : ℝ) (U : Set (Coords ℓ))
    (x : Point i j g) : Prop extends Valid P x where
  inside : coords P x ∈ U
  smooth : ContDiffAt ℝ ∞ (coords P) x
  bounds : |interaction P x| ∈ Set.Ioo l u
  sameSign : 0 < interaction P x * P.τ
  eta : (law P x toValid).η = P.η
  boundary : (law P x toValid).AtBoundary
  covariance : (law P x toValid).covariance = x first
  negative : x first < 0
  tau_fixed : g 0 = true → (law P x toValid).τ = P.τ
  nu_fixed : g 1 = true → (law P x toValid).ν = strength P (star P)
  root_fixed : g 2 = true → expect P (law P x toValid).triple.2.1 = rStar
  common : g 2 = true →
    (∑ k, ENNReal.ofReal (P.π k) • (law P x toValid).b k) = loading 1 rStar

variable [NeZero ℓ] (P : Population ℓ)

theorem member_nhds (hij : i < j) {l u : ℝ} (hl : 0 < l) (ht₁ : l < |P.τ|)
    (ht₂ : |P.τ| < u) (hb : P.B < 1) {U : Set (Coords ℓ)} (hU : U ∈ 𝓝 (independent P)) :
    ∀ᶠ x : Point i j g in 𝓝 0, x first < 0 → Member P l u U x := by
  have ht := abs_pos.mp (hl.trans ht₁)
  have h := regular_zero (g := g) P hij ht hb
  have hti := (smooth_interaction (x := (0 : Point i j g)) P).continuousAt
  have h₀ : ∀ᶠ x : Point i j g in 𝓝 0, l < |interaction P x| :=
    hti.abs.eventually (lt_mem_nhds (by simpa only [interaction_zero] using ht₁))
  have h₁ : ∀ᶠ x : Point i j g in 𝓝 0, |interaction P x| < u :=
    hti.abs.eventually (gt_mem_nhds (by simpa only [interaction_zero] using ht₂))
  have h₂ : ∀ᶠ x : Point i j g in 𝓝 0, 0 < interaction P x * P.τ :=
    (hti.mul continuousAt_const).eventually (lt_mem_nhds (by
      simpa only [Pi.mul_apply, interaction_zero, sq] using sq_pos_of_ne_zero ht))
  rw [← coords_zero (i := i) (j := j) (g := g) P ht hb] at hU
  filter_upwards [valid_nhds (g := g) P hij ht hb, h₀,h₁,h₂,
    (smooth_coords P h).continuousAt.preimage_mem_nhds hU] with x hx ha hb hs hu
  intro hneg
  refine ⟨hx,hu,smooth_coords P hx.regular,⟨ha,hb⟩,hs,rfl,law_boundary P x hx,
    ?_,hneg,?_,?_,?_,law_marginal P hx⟩
  · refine (congrArg (fun e : Triple ℓ => tilted P e.1 - 1) (law_triple P x hx)).trans ?_
    exact cov_q P hij x
  · intro ht
    change interaction P x = _
    simp [interaction,delta_known x ht]
  · intro hn
    change level P x = _
    simp [level,delta_known x hn]
  · intro hr
    rw [law_triple]
    simp [triple,expect_r,delta_known x hr]

/-- Lemma 20 including (49). Choose any two ordered propensity classes as
pivots. The ball and strip radii may be arbitrarily large. -/
theorem lemma20 (hij : i < j) (g : Given) {l u : ℝ} (hl : 0 < l)
    (ht₁ : l < |P.τ|) (ht₂ : |P.τ| < u) (hu : u < 1) (hb : P.B < 1)
    {U : Set (Coords ℓ)} (hU : U ∈ 𝓝 (independent P)) :
    Fintype.card (Index i j g) = dimension ℓ g ∧
      ∃ x : Point i j g, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ IsProbabilityMeasure (uniform x r) ∧
        (∀ y ∈ cube x r, Member P l u U y) ∧
        ∀ y ∈ cube x r, ∀ t ε : ℝ, 0 < t → 0 < ε →
          (uniform x r).real {z | distance P z y ≤ t ∧ |z first - y first| ≤ ε} ≤
            C * t ^ dimension ℓ g * min 1 (ε/t) := by
  obtain ⟨K,hK,S,hS,hD⟩ := profile_inverse (g := g) P hij hl ht₁ ht₂ hu hb
  have hs : ∀ᶠ x : Point i j g in 𝓝 0, x ∈ S := hS
  obtain ⟨x,r,hr,hx⟩ := negative_cube first (hs.and (member_nhds P hij hl ht₁ ht₂ hb hU))
  refine ⟨index_card hij g,x,r,(K/r)^dimension ℓ g,hr,by positivity,uniform_prob x hr,
    fun y hy => (hx y hy).2.2 (hx y hy).1,?_⟩
  intro y hy t ε ht hε
  rw [← index_card hij g]
  apply uniform_strip hr hK first (y := y) ht hε
  intro z hz
  exact ⟨(hD z (hx z hz.2).2.1 y (hx y hy).2.1).trans
    (mul_le_mul_of_nonneg_left hz.1.1 (zero_le_one.trans hK)), hz.1.2⟩

/-- The degree distribution, expected degree and interaction alone suffice to
start the construction. The auxiliary strength here plays no role. -/
def seed (w a : Fin ℓ → ℝ) (D t : ℝ) (hw : ∀ k, 0 < w k) (hw₁ : ∑ k, w k = 1)
    (ha : ∀ k, 0 < a k) (ho : StrictMono a) (ha₁ : ∑ k, w k * a k = 1)
    (hD : 0 < D) (ht : |t| < 1) : Population ℓ where
  «π» := w
  a := a
  b := fun _ => loading 1 rStar
  D := D
  τ := t
  ν := 1
  positive := hw
  total := hw₁
  propensity := ha
  ordered := ho
  prob := fun _ => loading_prob (fun j => by rw [prob_star]; norm_num)
  support := fun _ => loading_support _ _
  mean_a := ha₁
  mean_b := by
    have h : ∀ j, 0 < prob 1 rStar j := fun j => by rw [prob_star]; norm_num
    simp only [loading_mean h, mul_one, hw₁]
  degree_pos := hD
  interaction := ht
  strength := zero_lt_one

theorem independent_law (hij : i < j) (g : Given) (ht : P.τ ≠ 0) (hb : P.B < 1) :
    ∃ h : Valid P (0 : Point i j g), (law P 0 h).AtBoundary ∧
      coords P (0 : Point i j g) = independent P ∧
      (∀ k, (law P 0 h).b k = loading 1 rStar) ∧
      (law P 0 h).ν = strength P (star P) := by
  have h := (valid_nhds (g := g) P hij ht hb).self_of_nhds
  refine ⟨h,law_boundary P 0 h,coords_zero P ht hb,?_,level_zero P⟩
  intro k
  change loading ((triple P (0 : Point i j g)).1 k) ((triple P (0 : Point i j g)).2.1 k) = _
  rw [triple_zero P ht hb]
  rfl

omit [NeZero ℓ] in
theorem law_injective (hij : i < j) {x y : Point i j g} (hx : Valid P x) (hy : Valid P y)
    (he : law P x hx = law P y hy) : x = y := by
  have h := congrArg Population.triple he
  rw [law_triple,law_triple] at h
  exact (decode_triple P hij hx.regular).symm.trans
    ((congrArg (decode P i j g) h).trans (decode_triple P hij hy.regular))

end GraphClustering.Cube
end
