module

public import PressureVertex

/-! Conditional laws and moment errors at each observed degree. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.Degree
variable {ℓ : ℕ} {η : Param ℓ} {e e' : Triple ℓ} {δ R τ B M γ : ℝ}
variable {μ ν : ℕ → Measure ℝ}


structure Laws (η : Param ℓ) (e : Triple ℓ) (μ : ℕ → Measure ℝ) : Prop where
  prob : ∀ k, IsProbabilityMeasure (μ k)
  bounds : ∀ k, supported (μ k)
  r : ∀ k, first (μ k) = Degree.avg η e.2.1 k
  q : ∀ k, second (μ k) = Degree.avg η e.1 k

def LoadingPair (μ ν : ℕ → Measure ℝ) (b γ : ℝ) :=
  (ν = μ ∧ b ≤ 1 ∧ γ = 3/32*b^4) ∨ ((∀ k, 2/3 ≤ second (ν k)) ∧ γ = 0)

def scale (k : ℕ) := 1+(k:ℝ)^2

theorem scale_ge (k : ℕ) : 1 ≤ scale k ∧ (k:ℝ) ≤ scale k ∧ (k:ℝ)^2 ≤ scale k := by
  unfold scale
  refine ⟨le_add_of_nonneg_right (sq_nonneg _),?_,le_add_of_nonneg_left zero_le_one⟩
  nlinarith [sq_nonneg ((k:ℝ)-1/2)]

theorem LoadingPair.gamma (h : LoadingPair μ ν b γ) (hb : 0 ≤ b) : |γ| ≤ b^2 := by
  rcases h with ⟨_,hb',rfl⟩ | ⟨_,rfl⟩
  · rw [abs_of_nonneg (by positivity)]
    linarith [pow_le_pow_of_le_one hb hb' (show 2 ≤ 4 by decide),sq_nonneg b]
  · simp [sq_nonneg]

theorem load_at (h : Laws η e μ) (h' : Laws η e' ν) (hp : LoadingPair μ ν b γ)
    (k : ℕ) (hx : 0 ≤ x) (hb : 0 ≤ b) :
    ∃ a, LoadBound (μ k) (ν k) (ratio k x) b γ a := by
  have := h.prob k
  have := h'.prob k
  have ht := (ratio_bounds k hx).1
  rcases hp with ⟨rfl,hb',rfl⟩ | ⟨hq,rfl⟩
  · exact self_load (h'.bounds k) ht hb hb'
  · exact cross_load (h.bounds k) (h'.bounds k) (hq k) ht hb

theorem ratio_scale (k : ℕ) (hx : 0 ≤ x) (b : ℝ) :
    ratio k x ^ 2 + b^2 ≤ (x^2+b^2)*scale k := by
  obtain ⟨h₁,h₂⟩ := ratio_bounds k hx
  have h₃ := pow_le_pow_left₀ h₁ h₂ 2
  rw [mul_pow] at h₃
  unfold scale
  linarith [sq_nonneg x,mul_nonneg (sq_nonneg b) (sq_nonneg (k:ℝ))]

theorem Coeff.bounded_mono {a : Coeff} {u v : ℝ} (h : a.bounded u) (h' : u ≤ v) :
    a.bounded v := ⟨h.1.trans h',h.2.1.trans h',h.2.2.trans h'⟩

def exponent (ν : ℕ → Measure ℝ) (ρ x b : ℝ) (k : ℕ) (z : ℝ) :=
  log (site (ν k) k x b z) - (k:ℝ)/2*log (penalty ρ x)

theorem cross_bounds (h : Laws η e μ) (h' : Laws η e' ν) (k : ℕ) :
    0 ≤ crossR η e e' k ∧ crossR η e e' k ≤ 4 ∧
    0 ≤ crossQ η e e' k ∧ crossQ η e e' k ≤ 4 ∧ 0 ≤ Degree.avg η e.1 k ∧
    Degree.avg η e.1 k ≤ 2 := by
  have := h.prob k
  have := h'.prob k
  obtain ⟨hr,hr'⟩ := first_bounds (h.bounds k)
  obtain ⟨hs,hs'⟩ := first_bounds (h'.bounds k)
  obtain ⟨hq,hq'⟩ := second_bounds (h.bounds k)
  obtain ⟨hp,hp'⟩ := second_bounds (h'.bounds k)
  rw [crossR,crossQ,← h.r,← h'.r,← h.q,← h'.q]
  exact ⟨mul_nonneg hr hs,(mul_le_mul hr' hs' hs (by norm_num)).trans_eq (by norm_num),
    mul_nonneg hq hp,(mul_le_mul hq' hp' hp (by norm_num)).trans_eq (by norm_num),hq,hq'⟩

theorem exponent_bound (h : Laws η e μ) (h' : Laws η e' ν) (hp : LoadingPair μ ν b γ)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hA : 0 < A) (hx : 0 ≤ x) (hx' : x ≤ ρ) (hb : 0 ≤ b)
    (k : ℕ) :
    ∃ a : Coeff, a.bounded (10*(x^2+b^2)*scale k) ∧ ∀ z ∈ Set.Icc (0:ℝ) (√2),
      exponent ν ρ x b k z ≤ major η e e' ρ A x b γ k + a.error (μ k) z := by
  obtain ⟨a,ha⟩ := load_at h h' hp k hx hb
  refine ⟨a,Coeff.bounded_mono ha.1 ?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ratio_scale k hx b) (by norm_num)
  intro z hz
  have := h.prob k
  have := h'.prob k
  have hu := site_bound (h'.bounds k) (h.bounds k) k hx hb hz ha
  rw [h.r,h'.r,h.q,h'.q] at hu
  have he := pressure_degree k hr hr' (cross_bounds h h' k).1 hA hx hx' hb
  unfold exponent major
  unfold energy at he
  simp only [crossR,crossQ] at he ⊢
  linarith only [he,hu]

end GraphClustering.Pressure
end
