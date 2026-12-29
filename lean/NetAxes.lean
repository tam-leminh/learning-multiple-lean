module

public import NetGradient

/-! Free moment coordinates and their directional derivatives. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


abbrev Axis (ℓ : ℕ) := Bool × Fin ℓ

def axes (ℓ : ℕ) [NeZero ℓ] (g : Given) : Finset (Axis ℓ) :=
  let S := univ.erase (false,0)
  if g 2 then S.erase (true,0) else S

def val (e : Triple ℓ) (p : Axis ℓ) := if p.1 then e.2.1 p.2 else e.1 p.2

def root (η : Param ℓ) (e : Triple ℓ) := ∑ i, η.1 i * e.2.1 i

def coeffR (η : Param ℓ) (g : Given) (e : Triple ℓ) :=
  if g 2 then dR η e 0 / η.1 0 else 0

def gradient (η : Param ℓ) (g : Given) (e : Triple ℓ) (p : Axis ℓ) :=
  if p.1 then dR η e p.2 - coeffR η g e * η.1 p.2
  else dQ η e p.2 - (dQ η e 0 / η.1 0) * η.1 p.2

theorem mem_axes {p : Axis ℓ} :
    p ∈ axes ℓ g ↔ p ≠ (false,0) ∧ (g 2 = true → p ≠ (true,0)) := by
  cases hh : g 2 <;> simp [axes,hh,and_comm]

theorem axes_card :
    (axes ℓ g).card = 2 * ℓ - 1 - (if g 2 then 1 else 0) := by
  have h : (true,0) ∈ (univ : Finset (Axis ℓ)).erase (false,0) := by simp
  unfold axes
  dsimp only
  split <;> simp only [card_erase_of_mem h,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem axes_nonempty (hℓ : 2 ≤ ℓ) (g : Given) : (axes ℓ g).Nonempty := by
  rw [← card_pos,axes_card]
  split <;> omega

theorem linear_axes (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Valid η τ₀ τ B e) (hf : Valid η τ₀ τ B f) (g : Given) :
    linear η e f = (∑ p ∈ axes ℓ g, gradient η g e p * (val f p - val e p)) +
      coeffR η g e * (root η f - root η e) := by
  have hp := (hδ.trans_le (hη.weight 0)).ne'
  let H := fun p => gradient η g e p * (val f p - val e p)
  have h0 : H (false,0) = 0 := by simp [H,gradient,div_mul_cancel₀ _ hp]
  have hh : (∑ p ∈ axes ℓ g, H p) = ∑ p, H p := by
    have ha := sum_erase_add univ H (mem_univ (false,0))
    rw [h0,add_zero] at ha
    unfold axes
    dsimp only
    split
    · rename_i hg
      have h' : H (true,0) = 0 := by simp [H,gradient,coeffR,hg,div_mul_cancel₀ _ hp]
      have hm : (true,0) ∈ (univ : Finset (Axis ℓ)).erase (false,0) := by simp
      simpa only [h',add_zero,ha] using (sum_erase_add _ H hm)
    exact ha
  rw [linear_sum,hh,Fintype.sum_prod_type,Fintype.sum_bool]
  have hq : (∑ i, η.1 i * (f.1 i - e.1 i)) = 0 := by
    simp only [mul_sub,sum_sub_distrib,hf.total,he.total,sub_self]
  have hr : (∑ i, η.1 i * (f.2.1 i - e.2.1 i)) = root η f - root η e := by
    simp only [mul_sub,sum_sub_distrib,root]
  simp only [H,gradient,val,ite_true,Bool.false_eq_true,ite_false,sub_mul,mul_assoc,
    sum_sub_distrib,← mul_sum,hq,hr]
  ring

end GraphClustering.CandidateNet
end
