module

public import NetGrid

/-! The computable tests put each thinned list in a single layer. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}
variable {p : Info}


def Accurate (ℓ n : ℕ) (δ R τ B : ℝ) :=
  ∀ η : Param ℓ, ∀ e : Triple ℓ, InBox δ R η → Admissible η τ B e →
    |NetEval.approx n η e - rawProduct η e e| ≤ 1 / (n:ℝ)

theorem accurate (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) (hτ : τ < 1) (hB : B < 1) :
    ∀ᶠ n in atTop, Accurate ℓ n δ R τ B := NetEval.approx_error ℓ hδ R hτ hB

theorem Accept.near_strength (h : Range η δ R τ₀ τ B c) (hn : Accurate ℓ n δ R τ B)
    (hs : 1/(n:ℝ) ≤ s^2) (he : Accept n η τ₀ τ B g p (M*s^2) e) (hν : g 1 = true) :
    |cost η e - 1/p.strength^2| ≤ (M+1)*s^2 := by
  refine (abs_sub_le _ (NetEval.approx n η e) _).trans ?_
  rw [h.cost_eq,abs_sub_comm (rawProduct _ _ _)]
  exact (add_le_add ((hn _ _ h.box he.valid.toAdmissible).trans hs) (he.strength hν).2).trans_eq
    (by ring)

theorem Accept.layer (h : Range η δ R τ₀ τ B c) (hn : Accurate ℓ n δ R τ B)
    (hs : 1/(n:ℝ) ≤ s^2) (he : Accept n η τ₀ τ B g p (M*s^2) e)
    (hf : Accept n η τ₀ τ B g p (M*s^2) f) :
    Layer η g e f (2*(M+1)*s^2) := by
  refine ⟨fun ht => (he.interaction ht).trans (hf.interaction ht).symm,?_,?_⟩
  · intro hν
    refine (abs_sub_le _ (1/p.strength^2) _).trans ?_
    rw [abs_sub_comm _ (cost η f)]
    exact (add_le_add (he.near_strength h hn hs hν) (hf.near_strength h hn hs hν)).trans_eq
      (by ring)
  · intro hr
    refine (abs_sub_le _ p.moment _).trans ?_
    rw [abs_sub_comm _ (root η f)]
    exact (add_le_add (he.moment hr) (hf.moment hr)).trans (by linarith [sq_nonneg s])

theorem Range.selected (h : Range η δ R τ₀ τ B c) (hn : Accurate ℓ n δ R τ B)
    (hs : 1/(n:ℝ) ≤ s^2) (hs' : 0 ≤ s) (hD : 0 ≤ D) :
    Selected η τ₀ τ B g s (2*(M+1)) D (candidates n η τ₀ τ B g p M D s) := by
  have hh := thin_spec (mul_nonneg hD hs') (entries n η τ₀ τ B g p (M*s^2))
  have ha (x) (hx : x ∈ candidates n η τ₀ τ B g p M D s) := (mem_entries.mp (hh.2.1 _ hx)).2
  exact ⟨fun x hx => (ha x hx).valid,
    fun x hx y hy => (ha x hx).layer h hn hs (ha y hy),hh.1⟩

end GraphClustering.CandidateNet
end
