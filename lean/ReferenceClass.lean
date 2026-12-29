module

public import ReferenceMargin

/-! Uniform population assumptions for the single-law and two-law calculations. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}
open GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Empirical
variable {P Q : Population ℓ} {x : Fin n → Label ℓ} {τ K L B : ℝ}
open MeasureTheory
variable {A S ρ M b : ℝ} {j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {T l₀ : ℝ} {e e' : Triple ℓ}


def level (P : Population ℓ) := P.ν^2 * P.Phi

def gap (P Q : Population ℓ) := profileDistance P.η P.triple Q.η Q.triple

def joint (P Q : Population ℓ) := endpointProduct P.η P.triple Q.triple
def prodS (P Q : Population ℓ) := rawProduct P.η P.triple Q.triple
def tangent (P Q : Population ℓ) := slope P.η P.triple Q.triple (P.τ * Q.τ)

structure Range (P : Population ℓ) (δ T : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  big : 1 ≤ T
  degree_lo : 2*δ ≤ P.D
  degree_hi : P.D ≤ T
  lower : ∀ i, δ ≤ P.η.2 i
  upper : ∀ i, P.η.2 i ≤ T
  tau_lo : δ ≤ P.τ^2
  tau_hi : |P.τ| ≤ 1-δ
  graph : P.B ≤ 1-δ
  signal : level P ≤ 2

structure Partners (P Q : Population ℓ) (δ T : ℝ) : Prop where
  left : Range P δ T
  right : Range Q δ T
  same : Q.η = P.η
  sign : 0 < P.τ * Q.τ
  matched : level Q = level P
  separated : Q = P ∨ δ ≤ level P
  loads : Q = P ∨ (∀ k, 2/3 ≤ Degree.avg P.η P.triple.1 k) ∧
    (∀ k, 2/3 ≤ Degree.avg Q.η Q.triple.1 k)

theorem Range.self (hp : Range P δ T) : Partners P P δ T :=
  ⟨hp,hp,rfl,by rw [← sq]; exact hp.pos.trans_le hp.tau_lo,rfl,Or.inl rfl,Or.inl rfl⟩

theorem Range.box (hp : Range P δ T) : ∃ d, 0 < d ∧ InBox d T P.η := by
  obtain ⟨d,B₀,hd,hP,_⟩ := P.common_box P
  exact ⟨d,hd,{hP with rate_le := hp.upper}⟩

theorem Range.mean_lower (hp : Range P δ T) : δ ≤ P.D := by linarith [hp.pos,hp.degree_lo]

def cap (δ T : ℝ) := T + 2*T^2/δ

theorem Range.cap_le (hp : Range P δ T) : T ≤ cap δ T :=
  le_add_of_nonneg_right (div_nonneg (by positivity) hp.pos.le)

theorem Range.valid [NeZero ℓ] (hp : Range P δ T) : Valid P.η P.τ (cap δ T) := by
  obtain ⟨d,hd,hP⟩ := hp.box
  refine Empirical.valid hd hP P.interaction.le (hp.big.trans hp.cap_le) hp.cap_le ?_
  rw [P.mean_eq]
  have ht := zero_lt_one.trans_le hp.big
  have hd' := hp.pos
  have hc : 2*T^2/δ ≤ cap δ T := le_add_of_nonneg_left ht.le
  exact ((div_le_iff₀ hd').mp hc).trans (mul_le_mul_of_nonneg_left hp.mean_lower
    (ht.le.trans hp.cap_le))

theorem Partners.product (h : Partners P Q δ T) :
    δ ≤ P.τ*Q.τ ∧ P.τ*Q.τ ≤ 1-δ := by
  constructor
  · rw [← sq_le_sq₀ h.left.pos.le h.sign.le,mul_pow,sq δ]
    exact mul_le_mul h.left.tau_lo h.right.tau_lo h.left.pos.le (sq_nonneg _)
  · rw [← abs_of_pos h.sign,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) Q.interaction.le).trans h.left.tau_hi

theorem Range.admissible [NeZero ℓ] (h : Range P δ T) :
    Admissible P.η (1-δ) (1-δ) P.triple := by
  obtain ⟨d,hd,hP⟩ := h.box
  exact P.moments.admissible hd hP h.tau_hi (P.graph_level.trans_le h.graph)

theorem Partners.admissible [NeZero ℓ] (h : Partners P Q δ T) :
    Admissible P.η (1-δ) (1-δ) Q.triple := h.same ▸ h.right.admissible

theorem Partners.subcritical [NeZero ℓ] (h : Partners P Q δ T) :
    cg P.η * (P.τ*Q.τ) ≤ 1-δ := by
  obtain ⟨d,hd,hP⟩ := h.left.box
  have h₁ : cg P.η * P.τ^2 ≤ 1-δ := h.left.admissible.subcritical
  have h₂ : cg P.η * Q.τ^2 ≤ 1-δ := h.admissible.subcritical
  linarith only [h₁,h₂,mul_nonneg (cg_pos hd hP).le (sq_nonneg (P.τ-Q.τ))]

theorem Partners.bounds_J [NeZero ℓ] (h : Partners P Q δ T) :
    lowerJ δ T ≤ joint P Q ∧ joint P Q ≤ 4 := by
  obtain ⟨d,hd,hP⟩ := h.left.box
  exact ⟨endpoint_lower hd hP h.left.pos h.left.lower (P.mean_eq.trans_le h.left.degree_hi)
    h.left.admissible h.admissible,(endpointProduct_bounds hd hP h.left.admissible
    h.admissible).2.2⟩

theorem Partners.positive_J [NeZero ℓ] (h : Partners P Q δ T) : 0 < joint P Q :=
  (lowerJ_pos h.left.pos (zero_lt_one.trans_le h.left.big)).trans_le h.bounds_J.1

end GraphClustering.Reference
end
