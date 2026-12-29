module

public import NetBox

/-! Uniform Lipschitz estimate for the squared raw profile norm across mixtures. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


theorem norm_gap {ι : Type} {x y : ι → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : HasSum (fun i => x i ^ 2) (a^2))
    (hy : HasSum (fun i => y i ^ 2) (b^2)) :
    |a-b| ≤ √(∑' i, (x i - y i)^2) := by
  have hs : Summable (fun i => (x i - y i)^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
      linarith only [sq_nonneg (x i + y i)]) ((hx.summable.add hy.summable).mul_left 2)
  have hh := (hs.hasSum.sub (hx.mul_left (1-b/a))).sub (hy.mul_left (1-a/b))
  have h := HasSum.nonneg (fun i => ?_) hh
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have hq : (a-b)^2 = (1-b/a)*a^2 + (1-a/b)*b^2 := by field_simp; ring
    linarith
  have hnon := mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (x i/a - y i/b))
  convert hnon using 1
  field_simp
  ring

theorem raw_square (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : Admissible η τ B e) :
    HasSum (fun i => raw η e i ^ 2) (rawNorm η e ^ 2) ∧
      rawProduct η e e = rawNorm η e ^ 2 := by
  have hh : HasSum (fun i => raw η e i ^ 2) (rawProduct η e e) := by
    simpa only [sq] using rawProduct_hasSum hδ hη hB he he
  have hq : rawProduct η e e = rawNorm η e ^ 2 := by
    rw [rawNorm,Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),hh.tsum_eq]
  exact ⟨hq ▸ hh,hq⟩

def LipschitzCost (ℓ : ℕ) (δ R τ B L : ℝ) : Prop :=
  ∀ η ξ : Param ℓ, ∀ e f : Triple ℓ, InBox δ R η → InBox δ R ξ →
    Admissible η τ B e → Admissible ξ τ B f →
    |rawProduct η e e - rawProduct ξ f f| ≤ L * dist (η,e) (ξ,f)

theorem lipschitz_cost (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R)
    (hτ : τ < 1) (hB : B < 1) : ∃ L, 0 < L ∧ LipschitzCost ℓ δ R τ B L := by
  obtain ⟨C,hC,h⟩ := raw_lipschitz (ℓ := ℓ) hδ hR hτ hB
  let H := √(16 + R * 16/(1-B))
  refine ⟨(2*H+1)*C,by unfold H; positivity,?_⟩
  intro η ξ e f hη hξ he hf
  obtain ⟨ha,ha'⟩ := raw_square hδ hη hB he
  obtain ⟨hb,hb'⟩ := raw_square hδ hξ hB hf
  have he' := rawNorm_pos hδ hη hτ hB he
  have hf' := rawNorm_pos hδ hξ hτ hB hf
  have hd := (norm_gap he' hf' ha hb).trans (h _ _ _ _ hη hξ he hf)
  rw [ha',hb',sq_sub_sq,abs_mul,abs_of_pos (add_pos he' hf'),mul_assoc]
  exact mul_le_mul (by
    unfold H
    linarith [rawNorm_le hδ hη hτ hB he,rawNorm_le hδ hξ hτ hB hf])
    hd (abs_nonneg _) (by unfold H; positivity)

end GraphClustering.CandidateNet
end
