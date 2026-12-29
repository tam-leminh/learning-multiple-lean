module

public import IntervalScale

/-! A compact cube supplies all constants in the admissible graph pair bound. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z x y : Point i j g} {r K a u δ T δ₀ B₀ l : ℝ}
variable {B₁ B₂ : ℝ}


structure Limits (h : Region P a u U z r K) (δ T δ₀ B₀ B₁ B₂ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/2
  big : 1 ≤ T
  box_pos : 0 < δ₀
  box_le : δ₀ ≤ T
  box : InBox δ₀ T P.η
  cap : 0 ≤ B₀
  mid : B₀ < B₁
  upper : B₁ < B₂
  sub : B₂ < 1
  graph : ∀ l x, (h.pop l x).B ≤ B₀
  degree_lo : 2*δ ≤ P.D
  degree_hi : P.D ≤ T
  rate_lo : δ ≤ δ₀
  tau_lo : δ ≤ a^2
  tau_hi : u ≤ 1-δ
  graph_gap : B₀ ≤ 1-δ

theorem Region.limits [NeZero ℓ] (h : Region P a u U z r K) :
    ∃ δ T δ₀ B₀ B₁ B₂, Limits h δ T δ₀ B₀ B₁ B₂ := by
  obtain ⟨δ₀,S,hd,hbox,_⟩ := P.common_box P
  obtain ⟨B₀,hb,hb',hg⟩ := h.graph_bound
  obtain ⟨B₁,h1,h1'⟩ := exists_between hb'
  obtain ⟨B₂,h2,h2'⟩ := exists_between h1'
  let T := max (max (max S 1) δ₀) P.D
  have hT : S ≤ T := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  let δ := min (min (min (1/2) (P.D/2)) δ₀) (min (min (a^2) (1-u)) (1-B₀))
  have hm : 0 < δ := by
    have := h.low
    have := P.degree_pos
    have ht := sub_pos.mpr h.high
    have hu := sub_pos.mpr hb'
    unfold δ
    positivity
  obtain ⟨hL,hR⟩ := le_min_iff.mp (le_refl δ)
  obtain ⟨hP,hr⟩ := le_min_iff.mp hL
  obtain ⟨hs,hD⟩ := le_min_iff.mp hP
  obtain ⟨hta,hg'⟩ := le_min_iff.mp hR
  obtain ⟨ha,hu⟩ := le_min_iff.mp hta
  exact ⟨δ,T,δ₀,B₀,B₁,B₂,hm,hs,le_max_of_le_left (le_max_of_le_left (le_max_right _ _)),
    hd,le_max_of_le_left (le_max_right _ _),
    {hbox with rate_le := fun k => (hbox.rate_le k).trans hT},hb,h1,h2,h2',hg,
    by linarith only [hD],le_max_right _ _,hr,ha,by linarith only [hu],by linarith only [hg']⟩

variable {h : Region P a u U z r K}

theorem Limits.range (b : Limits h δ T δ₀ B₀ B₁ B₂) (hl : 1/2 ≤ l) (hu : l ≤ 2)
    (x : Point i j g) : Reference.Range (h.pop l x) δ T := by
  have ht : |(h.pop l x).τ| ∈ Set.Ioo a u := (h.member _ (h.inside_mem x)).bounds
  refine ⟨b.pos,by linarith [b.small],b.big,b.degree_lo,b.degree_hi,
    fun k => b.rate_lo.trans (b.box.rate k),b.box.rate_le,?_,ht.2.le.trans b.tau_hi,
    (b.graph _ _).trans b.graph_gap,(h.signal (by linarith : 0 < l) x).le.trans hu⟩
  refine b.tau_lo.trans ?_
  simpa using pow_le_pow_left₀ h.low.le ht.1.le 2

theorem Limits.pair [NeZero ℓ] (b : Limits h δ T δ₀ B₀ B₁ B₂)
    (hl : 1/2 ≤ l) (hu : l ≤ 2) (hx : x ∈ Cube.cube z r) (hy : y ∈ Cube.cube z r) :
    Reference.Partners (h.pop l x) (h.pop l y) δ T := by
  have hp : 0 < l := by linarith only [hl]
  exact ⟨b.range hl hu x,b.range hl hu y,(h.eta l y).trans (h.eta l x).symm,h.sign l x y,
    (h.signal hp y).trans (h.signal hp x).symm,Or.inr ((b.small.trans hl).trans (h.signal hp x).ge),
    Or.inr ⟨h.loads b.box_pos b.box hx l,h.loads b.box_pos b.box hy l⟩⟩

end GraphClustering.Interval
end
