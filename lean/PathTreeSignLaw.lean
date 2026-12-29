module

public import PathTreeSign

/-! The tree sign average in terms of the joint graph law. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree

variable {j ℓ n : ℕ}

def baseProb (n : ℕ) (η : Param ℓ) (x : Fin (j+1) → Fin ℓ) (e : EdgeAt j) : ℝ :=
  η.2 (x e.val.1) * η.2 (x e.val.2) / mean η / n

theorem slot_product (f : EdgeAt j → ℝ) :
    (∏ e, f e) = ∏ i : Fin j, f (Endpoint.pathSlot i) := by
  symm
  refine Fintype.prod_bijective Endpoint.pathSlot ?_ _ _ (fun _ => rfl)
  constructor
  · intro i k h
    exact Fin.castSucc_injective _ (congrArg (fun e => e.val.1) h)
  · intro e
    obtain ⟨i,_,hi⟩ := mem_image.mp e.property
    exact ⟨i,Subtype.ext hi⟩

theorem signs_telescope (z : Signs j) :
    (∏ e, sign z e) = vertexSign (z 0) * vertexSign (z (Fin.last j)) := by
  rw [slot_product]
  exact path_sign (fun i => vertexSign (z i))
    (fun v => by cases h : z v <;> norm_num [vertexSign]) j id

def centeredProduct (trace : Bool) (p : EdgeAt j → ℝ) (z : Signs j) (b : Flags j) :=
  if trace then (∏ e, (bit (b e) - p e))^2
  else vertexSign (z 0) * vertexSign (z (Fin.last j)) * ∏ e, (bit (b e) - p e)

theorem weight_flags (trace : Bool) (n : ℕ) (η : Param ℓ) (τ : ℝ)
    (x : Fin (j+1) → Fin ℓ) (z : Signs j) (b : Flags j) :
    weight trace (baseProb n η x) τ z b =
      Endpoint.flagWeight n η τ (fun i => (x i,z i)) (line j) b *
        centeredProduct trace (baseProb n η x) z b := by
  have h (e : EdgeAt j) : baseProb n η x e * (1 + τ * sign z e) =
      rate η τ (x e.val.1,z e.val.1) (x e.val.2,z e.val.2) / n := by
    unfold baseProb sign rate
    cases hl : z e.val.1 <;> cases hr : z e.val.2 <;> simp [vertexSign] <;> ring
  unfold weight factor
  rw [prod_mul_distrib]
  congr 1
  · refine prod_congr rfl fun e _ => ?_
    rw [h]
  · cases trace
    · simp only [centeredProduct,Bool.false_eq_true,ite_false,prod_mul_distrib,signs_telescope]
    · simp [centeredProduct,prod_pow]

/-- At fixed path types, sum the graph expectations with the path labels
and observed flags pinned. The result uses the same product weights as the
sign average, including the open path's two endpoint signs. -/
theorem actual_average (trace : Bool) (η : Param ℓ) (τ : ℝ)
    (x : Fin (j+1) → Fin ℓ) (f : Fin (j+1) ↪ Fin n) (T : ℕ → ℕ → ℝ) :
    (∑ z : Signs j, ∑ b : Flags j, centeredProduct trace (baseProb n η x) z b *
      Endpoint.pinned η τ (line j) b (fun i => (x i,z i)) f 0 (Fin.last j) T) =
    (∏ i, η.1 (x i)) * avg trace (baseProb n η x) τ
      (fun z b => Endpoint.givenFlags n η τ (line j) b (fun i => (x i,z i)) 0 (Fin.last j) T) := by
  simp only [avg, sum_div, mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun b _ => ?_
  rw [Endpoint.pinned_eq η τ (line_simple j), weight_flags]
  simp only [labelWeight, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

end GraphClustering.Path.Tree
end

