module

public import NetFilter
public import NetAdjust

/-! Coverage by an accepted point near the critical level. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}
variable {B₀ l : ℝ}


def height (R B : ℝ) := (√(16 + R*16/(1-B)))^2

theorem height_nonneg (R B : ℝ) : 0 ≤ height R B := sq_nonneg _

theorem phi_bound (hδ : 0 < δ) (hη : InBox δ R P.η) (hτ : τ < 1) (hB : B < 1)
    (he : Admissible P.η τ B P.triple) :
    P.Phi ≤ height R B := by
  rw [← P.raw_product,(raw_square hδ hη hB he).2]
  exact pow_le_pow_left₀ (sqrt_nonneg _) (rawNorm_le hδ hη hτ hB he) _

theorem near_level (hδ : 0 < δ) (hη : InBox δ R P.η) (hτ : τ < 1) (hB : B < 1)
    (he : Admissible P.η τ B P.triple)
    (hl : 1/2 ≤ P.ν^2 * P.Phi) (hs : |P.ν^2 * P.Phi - 1| ≤ s^2) :
    |P.Phi - 1/P.ν^2| ≤ 2*height R B * s^2 := by
  have hp := P.strength
  have hv : 1/P.ν^2 ≤ 2*height R B := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left (phi_bound hδ hη hτ hB he) (sq_nonneg P.ν)])
  rw [show P.Phi - 1/P.ν^2 = 1/P.ν^2 * (P.ν^2*P.Phi - 1) by field_simp,
    abs_mul,abs_of_pos (by positivity : 0 < 1/P.ν^2)]
  exact mul_le_mul hv hs (abs_nonneg _) ((by positivity : 0 ≤ 1/P.ν^2).trans hv)

def margin (R B L U : ℝ) := 1 + (L+U)*(4*U+1) + 2*height R B

theorem margin_nonneg (hL : 0 ≤ L) (hU : 0 ≤ U) : 0 ≤ margin R B L U := by
  unfold margin
  have := height_nonneg R B
  positivity

theorem Close.accept (h : Close n P ξ τ₀ B₀ B U a) (hp : Feasible P δ R τ₀ τ B₀)
    (hξ : Range ξ δ R τ₀ τ B c) (hB : B₀ ≤ B)
    (hU : 0 ≤ U) (hu : Stable ℓ δ R U)
    (hL : 0 ≤ L) (hc : LipschitzCost ℓ δ R τ B L)
    (hn : Accurate ℓ n δ R τ B)
    (hl : 1/2 ≤ P.ν^2 * P.Phi) (hs : |P.ν^2 * P.Phi - 1| ≤ s^2)
    (ha : a ≤ s^2) (he : Valid ξ τ₀ τ B e)
    (ht : g 0 = true → e.2.2 = P.τ)
    (hd : dist (ξ,e) (P.η,P.triple) ≤ (4*U+1)*a) :
    Accept n ξ τ₀ τ B g (supplied g P) (margin R B L U*s^2) e := by
  have hf := hp.valid hξ.pos hξ.weak hB
  have hd' := hd.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have hz := height_nonneg R B
  refine ⟨he,fun h0 => by simpa only [supplied,h0,ite_true] using ht h0,?_,?_⟩
  · intro hν
    simp only [supplied,hν,ite_true]
    refine ⟨P.strength,(abs_sub_le _ (rawProduct ξ e e) _).trans ?_⟩
    refine (add_le_add ((hn _ _ hξ.box he.toAdmissible).trans (h.mesh.trans ha))
      (abs_sub_le _ P.Phi _)).trans ?_
    have hb := (hc ξ _ e _ hξ.box hp.box he.toAdmissible hf.toAdmissible).trans
      (mul_le_mul_of_nonneg_left hd' hL)
    rw [P.raw_product] at hb
    have hh := near_level hξ.pos hp.box hξ.strong hξ.limit hf.toAdmissible hl hs
    unfold margin
    linarith only [hb,hh,show 0 ≤ U*((4*U+1)*s^2) by positivity]
  · intro hr
    simp only [supplied,hr,ite_true]
    have hh := (hu ξ _ e _ hξ.box hp.box (he.dist_zero hξ.strong) (hf.dist_zero hξ.strong)).rootDiff
    refine (hh.trans (mul_le_mul_of_nonneg_left hd' hU)).trans ?_
    unfold margin
    linarith only [sq_nonneg s,show 0 ≤ L*((4*U+1)*s^2) by positivity,
      show 0 ≤ height R B * s^2 by positivity]

theorem Close.cover (h : Close n P ξ τ₀ B₀ B U a) (hp : Feasible P δ R τ₀ τ B₀)
    (hξ : Range ξ δ R τ₀ τ B c) (hB : B₀ ≤ B)
    (hU : 0 ≤ U) (hu : Stable ℓ δ R U)
    (hL : 0 ≤ L) (hc : LipschitzCost ℓ δ R τ B L)
    (hV : 0 ≤ V) (hv : Geometry ℓ δ R τ₀ τ B V)
    (hn : Accurate ℓ n δ R τ B)
    (hl : 1/2 ≤ P.ν^2 * P.Phi) (hlv : |P.ν^2 * P.Phi - 1| ≤ s^2)
    (ha : a ≤ s^2) (hs : 0 < s) (hs' : s ≤ 1)
    (g : Given) (hD : 0 ≤ D) :
    ∃ f ∈ candidates n ξ τ₀ τ B g (supplied g P) (margin R B L U) D s,
      gap P.η P.triple ξ f ≤ V*(4*U+1+D)*s := by
  have he := hp.valid hξ.pos hξ.weak hB
  obtain ⟨i,hw,ht,hd⟩ := rounded h.size g he.toAdmissible
  obtain ⟨hz,hv',hd'⟩ := h.adjust hp hξ hB hU hu hw ht (hd.trans h.mesh)
  have ht' (h0 : g 0 = true) :
      (CandidateNet.adjust ξ (grid g (supplied g P) i)).2.2 = P.τ := by
    simp only [CandidateNet.adjust,grid,supplied,h0,ite_true]
  have hx := h.accept hp hξ hB hU hu hL hc hn hl hlv ha hv' ht' hd'
  have hlist := thin_spec (mul_nonneg hD hs.le)
    (entries n ξ τ₀ τ B g (supplied g P) (margin R B L U*s^2))
  obtain ⟨f,hf,hf'⟩ := hlist.2.2 _ (mem_entries.mpr ⟨⟨i,hz,rfl⟩,hx⟩)
  have hg := (mem_entries.mp (hlist.2.1 _ hf)).2.valid
  refine ⟨f,hf,(hv _ _ _ _ hp.box hξ.box he hg).1.trans ?_⟩
  rw [mul_assoc V]
  apply mul_le_mul_of_nonneg_left _ hV
  refine (dist_triangle _ (ξ,CandidateNet.adjust ξ (grid g (supplied g P) i)) _).trans ?_
  rw [dist_comm (P.η,P.triple)]
  conv_lhs => rhs; rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact (add_le_add (hd'.trans (mul_le_mul_of_nonneg_left
    (ha.trans (by nlinarith : s^2 ≤ s)) (by positivity))) hf').trans_eq (by ring)

end GraphClustering.CandidateNet
end
