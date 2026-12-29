module

public import NetRegular

/-! Packing in balls of the full countable profile metric. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


theorem sq_diff {x y : Coord → ℝ} (hx : Summable fun i => x i^2) (hy : Summable fun i => y i^2) :
    Summable fun i => (x i - y i)^2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
    linarith only [sq_nonneg (x i + y i)]) ((hx.add hy).mul_left 2)

theorem ball_diameter {x y z : Coord → ℝ} (hx : Summable fun i => x i^2)
    (hy : Summable fun i => y i^2) (hz : Summable fun i => z i^2)
    (h : difference x z ≤ r) (h' : difference y z ≤ r) : difference x y ≤ 2*r := by
  obtain ⟨hr,hx'⟩ := Real.sqrt_le_iff.mp h
  have hy' := (Real.sqrt_le_iff.mp h').2
  have hh := ((sq_diff hx hz).hasSum.add (sq_diff hy hz).hasSum).mul_left 2
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,(hasSum_le ?_ (sq_diff hx hy).hasSum hh).trans ?_⟩
  · intro i
    linarith only [sq_nonneg (x i + y i - 2*z i)]
  linarith only [hx',hy']

theorem Range.square_sum (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e) :
    Summable fun i => profile η e i ^ 2 := by
  simpa only [sq] using
    (profileProduct_hasSum h.pos h.box h.limit he.toAdmissible he.toAdmissible).summable

def ball (η : Param ℓ) (S : Finset (Triple ℓ)) (z : Coord → ℝ) (r : ℝ) :=
  S.filter fun e => difference (profile η e) z ≤ r

theorem Range.profile_count (h : Range η δ R τ₀ τ B c)
    (hℓ : 2 ≤ ℓ) (hL : 0 ≤ L) (hcost : LipschitzCost ℓ δ R τ B L)
    (hV : 1 ≤ V) (hv : Geometry ℓ δ R τ₀ τ B V)
    (hs : 0 < s) (hs' : s ≤ 1) (hK : 0 ≤ K) {S : Finset (Triple ℓ)}
    (hS : Selected η τ₀ τ B g s K (diameter ℓ δ R τ₀ B c K L) S)
    (hr : s ≤ r) (z : Coord → ℝ) (hz : Summable fun i => z i^2) :
    ((ball η S z r).card:ℝ) ≤ countFactor ℓ g (V*2) * (r/s)^(dimension ℓ g) := by
  have hv0 := zero_lt_one.trans_le hV
  have hr' := hs.trans_le hr
  have h' := hS.subset (filter_subset (fun e => difference (profile η e) z ≤ r) S)
  rcases (ball η S z r).eq_empty_or_nonempty with hb|⟨e,he⟩
  · rw [hb,card_empty,Nat.cast_zero]
    unfold countFactor
    positivity
  apply h.count_near hℓ hL hcost hs hs' hK h' (by linarith) hr e
  intro f hf
  have h₁ := h'.valid _ he
  have h₂ := h'.valid _ hf
  have hd := (hv η η f e h.box h.box h₂ h₁).2
  rw [Prod.dist_eq,dist_self,zero_add,max_eq_right dist_nonneg] at hd
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left (ball_diameter
    (h.square_sum h₂) (h.square_sum h₁) hz (mem_filter.mp hf).2 (mem_filter.mp he).2) hv0.le)

end GraphClustering.CandidateNet
end
