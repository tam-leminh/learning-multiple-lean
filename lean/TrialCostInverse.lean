module

public import TrialCostVector

/-! Successive rank-one updates compute the clipped inverse using only scalar gates. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialCost

open Probe ContinuousLinearMap InnerProductSpace Real
open scoped RealInnerProductSpace

variable {X : Type} {S T : Set (X → ℝ)} {n p k a b c : ℕ}
  {u v : X → E n} {M : X → Rect n p} {H : X → Op n} {f : X → ℝ}


def gram (v : Fin n → E n) (s : Finset (Fin n)) : Op n :=
  1 + ∑ i ∈ s, rankOne ℝ (v i) (v i)

theorem gram_apply (v : Fin n → E n) (s : Finset (Fin n)) (x : E n) :
    gram v s x = x + ∑ i ∈ s, ⟪v i,x⟫ • v i := by
  simp [gram,sum_apply,rankOne_apply]

theorem gram_pos (v : Fin n → E n) (s : Finset (Fin n)) (x : E n) :
    0 ≤ ⟪gram v s x,x⟫ := by
  rw [gram_apply,inner_add_left,real_inner_self_eq_norm_sq,sum_inner]
  refine add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => ?_)
  rw [real_inner_smul_left]
  exact mul_self_nonneg _

def update (B : Op n) (w : E n) : Op n :=
  B - (1+⟪w,B w⟫)⁻¹ • (rankOne ℝ (B w) w * B)

theorem update_apply (B : Op n) (w x : E n) :
    update B w x = B x - (1+⟪w,B w⟫)⁻¹ • (⟪w,B x⟫ • B w) := by
  change B x - (1+⟪w,B w⟫)⁻¹ • (rankOne ℝ (B w) w (B x)) = _
  rw [rankOne_apply]

theorem gram_update (v : Fin n → E n) (s : Finset (Fin n)) (j : Fin n) (hj : j ∉ s)
    (B : Op n) (hB : gram v s * B = 1) :
    gram v (insert j s) * update B (v j) = 1 := by
  have hu (y : E n) : gram v s (B y) = y := congrArg (fun g : Op n => g y) hB
  let w := v j
  have hp := gram_pos v s (B w)
  rw [hu] at hp
  have hn : (1+⟪w,B w⟫) ≠ 0 := by positivity
  have he : gram v (insert j s) = gram v s + rankOne ℝ w w := by
    rw [gram,gram,sum_insert hj,add_comm (rankOne _ _ _),add_assoc]
  rw [he]
  ext1 x
  change gram v s (update B w x) + rankOne ℝ w w (update B w x) = x
  rw [update_apply,map_sub,map_smul,map_smul,hu,hu,rankOne_apply,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,smul_smul]
  have hs : ⟪w,B x⟫ - (1+⟪w,B w⟫)⁻¹ * (⟪w,B x⟫ * ⟪w,B w⟫) =
      (1+⟪w,B w⟫)⁻¹ * ⟪w,B x⟫ := by field_simp; ring
  rw [hs,sub_add_cancel]

def cols (r D : ℝ) (H : Op n) (i : Fin n) : E n := (r/D^2) • (H^2) (e i)

theorem gram_cols {H : Op n} (hH : Probe.Sym H) (r D : ℝ) :
    gram (cols r D H) univ = 1 + (r^2/D^4) • H^4 := by
  ext1 x
  rw [gram_apply,fourth_sq]
  change x + _ = x + (r^2/D^4) • ((H^2)^2) x
  rw [square_eval (H^2)]
  apply congrArg (x + ·)
  conv_rhs => rw [← expand ((H^2) x),map_sum,Finset.smul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_smul,cols,real_inner_smul_left,sym_inner (sym_square hH),e_inner,smul_smul,smul_smul]
  congr 1
  rw [show D^4 = (D^2)^2 by ring]
  ring

def updateCost (n a : ℕ) :=
  0 + (0 + dot n a (dot n a 0) + 1 + 1 + (dot n a 0 + dot n a 0 + 1) + 1) + 1

theorem Mat.update {B : X → Op n} (hB : Mat S 0 B) (hu : Vec S a u) :
    Mat S (updateCost n a) (fun x => TrialCost.update (B x) (u x)) := by
  intro i j
  have hj : Vec S 0 (fun x => B x (e j)) := fun t => hB t j
  have hs := ((Can.const S 1).add (hu.inner (hB.apply hu))).inv
  exact (hj.sub (Vec.smul hs (Vec.smul (hu.inner hj) (hB.apply hu))) i).congr
    fun x => congrArg (fun z : E n => z i) (update_apply _ _ _).symm

theorem Mat.weaken (hM : Mat S a M) (h : S ⊆ T) : Mat T a M :=
  fun i j => (hM i j).weaken h

theorem Vec.weaken (hu : Vec S a u) (h : S ⊆ T) : Vec T a u :=
  fun i => (hu i).weaken h

theorem Mat.store (hM : Mat S a M) : ∃ T, Run S (n*p*a) T ∧ Mat T 0 M := by
  obtain ⟨T,ht,hu⟩ := hM.save
  exact ⟨T,ht,fun i j => Can.input (hu i j)⟩

theorem Vec.store (hu : Vec S a u) : ∃ T, Run S (n*a) T ∧ Vec T 0 u := by
  obtain ⟨T,ht,hv⟩ := hu.save
  exact ⟨T,ht,fun i => Can.input (hv i)⟩

theorem inverse_registers (w : X → Fin n → E n) (hw : ∀ i, Vec S a (fun x => w x i))
    (s : Finset (Fin n)) :
    ∃ T, Run S (s.card * (n*n*updateCost n a)) T ∧
      ∃ B : X → Op n, Mat T 0 B ∧ ∀ x, gram (w x) s * B x = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    exact ⟨_,.nil,fun _ => 1,fun i j => Can.const _ (e j i),fun _ => by simp [gram]⟩
  | @insert j s hj ih =>
    obtain ⟨U,hu,B,hB,he⟩ := ih
    obtain ⟨V,hv,hf⟩ := (hB.update ((hw j).weaken hu.inputs)).store
    obtain ⟨T,ht,_,hvt⟩ := hu.append hv (Set.Subset.refl U)
    rw [card_insert_of_notMem hj,Nat.succ_mul]
    exact ⟨T,ht,_,hf.weaken hvt,fun x => gram_update _ s j hj _ (he x)⟩

def clipCost (n : ℕ) :=
  n * (n*n*updateCost n (0+dot n 0 0+1)) + n*n*dot n 0 0

theorem Mat.clip (hH : Mat S 0 H) (hs : ∀ x, Probe.Sym (H x)) (r D : ℝ) :
    ∃ T, Run S (clipCost n) T ∧ Mat T 0 (fun x => Probe.clip r D (H x)) := by
  have hw (i : Fin n) : Vec S (0+dot n 0 0+1) (fun x => cols r D (H x) i) := by
    refine Vec.smul (Can.const S (r/D^2)) ?_
    intro j
    simp only [pow_two]
    exact hH.mul hH j i
  obtain ⟨U,hu,B,hB,he⟩ := inverse_registers _ hw univ
  rw [card_univ,Fintype.card_fin] at hu
  obtain ⟨V,hv,hf⟩ := ((hH.weaken hu.inputs).mul hB).store
  obtain ⟨T,ht,_,hvt⟩ := hu.append hv (Set.Subset.refl U)
  have hi (x : X) : Ring.inverse (1 + (r^2/D^4) • H x ^4) = B x := by
    have hk := he x
    rw [gram_cols (hs x)] at hk
    exact left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (clip_unit (hs x) r D)) hk
  refine ⟨T,ht,fun i j => ((hf i j).weaken hvt).congr fun x => ?_⟩
  simp only [Probe.clip,hi]

end GraphClustering.TrialCost
end
