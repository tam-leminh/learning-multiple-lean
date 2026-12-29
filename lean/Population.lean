module

public import FixedCommon

/-! Population notation for the two fixed laws in Proposition 3. One probability
measure per propensity specifies the arbitrary joint law of the finite propensity
and the real loading. The two scale constraints are part of the model. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open GraphClustering.Degree
open scoped Topology Classical

namespace GraphClustering.LocalLaw

structure Population (ℓ : ℕ) where
  π : Fin ℓ → ℝ
  a : Fin ℓ → ℝ
  b : Fin ℓ → Measure ℝ
  D : ℝ
  τ : ℝ
  ν : ℝ
  positive : ∀ i, 0 < π i
  total : ∑ i, π i = 1
  propensity : ∀ i, 0 < a i
  ordered : StrictMono a
  prob : ∀ i, IsProbabilityMeasure (b i)
  support : ∀ i, ∀ᵐ t ∂b i, t ∈ Set.Icc (0:ℝ) 2
  mean_a : ∑ i, π i * a i = 1
  mean_b : ∑ i, π i * (∫ t, t ∂b i) = 1
  degree_pos : 0 < D
  interaction : |τ| < 1
  strength : 0 < ν

namespace Population

variable {ℓ : ℕ} (P : Population ℓ)

instance (i : Fin ℓ) : IsProbabilityMeasure (P.b i) := P.prob i

def η : Param ℓ := (P.π, fun i => P.D * P.a i)

def triple : Triple ℓ :=
  (fun i => ∫ t, t ∂P.b i, fun i => ∫ t, Real.sqrt t ∂P.b i, P.τ)

/-- E[ab] - 1, since E[a] = E[b] = 1. -/
def covariance : ℝ := (∑ i, P.π i * P.a i * (∫ t, t ∂P.b i)) - 1

def B : ℝ := P.D * P.τ^2 * ∑ i, P.π i * (P.a i)^2

/-- The two terms in the population recovery parameter. -/
def Phi : ℝ :=
  (∑' k, mass P.η k * (avg P.η P.triple.1 k)^2) +
    P.D * P.τ^2 / (1 - P.B) * (∑' k, sizeMass P.η k * (avg P.η P.triple.2.1 k)^2)^2

def AtBoundary : Prop := P.B < 1 ∧ P.ν ^ 2 * P.Phi = 1

theorem mean_eq : mean P.η = P.D := by
  simp only [mean, η, mul_left_comm (P.π _) P.D, ← mul_sum, P.mean_a, mul_one]

theorem moments : Moments P.η P.triple P.b :=
  ⟨P.support, fun _ => rfl, fun _ => rfl, P.mean_b⟩

theorem covariance_eq : Degree.covariance P.η P.triple = P.covariance := by
  rw [P.moments.covariance_eq, P.mean_eq]
  simp only [η, mul_div_cancel_left₀ _ P.degree_pos.ne', covariance]

theorem graph_level : cg P.η * P.triple.2.2^2 = P.B := by
  rw [cg, P.mean_eq]
  change (∑ i, P.π i * (P.D * P.a i)^2) / P.D * P.τ^2 = _
  simp only [mul_pow, mul_left_comm (P.π _) (P.D^2), ← mul_sum, B]
  have hd := P.degree_pos
  field_simp

theorem raw_product : rawProduct P.η P.triple P.triple = P.Phi := by
  rw [rawProduct, P.mean_eq, ← sq P.triple.2.2, P.graph_level, Phi]
  simp only [vertexProduct, endpointProduct, ← sq, div_mul_eq_mul_div, show P.triple.2.2 = P.τ from rfl]

private theorem eventually_box :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), InBox δ (∑ i, P.η.2 i) P.η := by
  have hd (i) : 0 < P.η.2 i := mul_pos P.degree_pos (P.propensity i)
  have hw : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ ≤ P.π i :=
    eventually_all.mpr fun i => (ge_mem_nhds (P.positive i)).filter_mono nhdsWithin_le_nhds
  have hy : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ ≤ P.η.2 i :=
    eventually_all.mpr fun i => (ge_mem_nhds (hd i)).filter_mono nhdsWithin_le_nhds
  have hg : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i < j → P.η.2 i + δ ≤ P.η.2 j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i < j
    · have hp : 0 < P.η.2 j - P.η.2 i :=
        sub_pos.mpr (mul_lt_mul_of_pos_left (P.ordered hij) P.degree_pos)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp)] with t ht
      exact fun _ => add_comm t _ ▸ le_sub_iff_add_le.mp ht
    · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [hw, hy, hg] with δ h₁ h₂ h₃
  refine ⟨h₁, fun i => ?_, P.total, h₂, fun i => ?_, h₃⟩
  · exact (single_le_sum (f:=P.π) (fun j _ => (P.positive j).le) (mem_univ i)).trans_eq P.total
  · exact single_le_sum (f:=P.η.2) (fun j _ => (hd j).le) (mem_univ i)

theorem common_box (Q : Population ℓ) :
    ∃ δ R : ℝ, 0 < δ ∧ InBox δ R P.η ∧ InBox δ R Q.η := by
  obtain ⟨δ, ⟨hp,hq⟩,hd⟩ := ((P.eventually_box.and Q.eventually_box).and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Set.Ioi 0)).exists
  refine ⟨δ, max (∑ i, P.η.2 i) (∑ i, Q.η.2 i), hd, ?_, ?_⟩
  · exact {hp with rate_le := fun i => (hp.rate_le i).trans (le_max_left _ _)}
  · exact {hq with rate_le := fun i => (hq.rate_le i).trans (le_max_right _ _)}

/-- Recover the edge probability in Section 2, including the sign interaction. -/
theorem edge_probability {n : ℕ} (x : Fin n → Label ℓ) {i j : Fin n} (hij : i < j) :
    edgeRate P.η P.τ x (i,j) =
      P.D * P.a (x i).1 * P.a (x j).1 / n *
        (1 + P.τ * sign (x i) * sign (x j)) := by
  simp only [edgeRate, ite_eq_left hij, mean_eq]
  have hd := P.degree_pos
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  simp only [η, sign]
  cases h : (x i).2 <;> cases h' : (x j).2 <;> norm_num <;> field_simp <;> ring

theorem calibration [NeZero ℓ] {δ R τ B₀ : ℝ}
    (hδ : 0 < δ) (hη : InBox δ R P.η) (hB : B₀ < 1)
    (he : Admissible P.η τ B₀ P.triple) (hp : P.AtBoundary) :
    P.ν * rawNorm P.η P.triple = 1 := by
  rw [rawNorm_eq hδ hη hB he, P.raw_product]
  have hν := P.strength
  have heq : P.Phi = 1 / P.ν ^ 2 :=
    (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hp.2)
  rw [heq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hν.le]
  field_simp

end Population

end GraphClustering.LocalLaw
end
