module

public import ReferenceCount

/-! Two graph interaction factors averaged over simple outcomes of the pairing. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {s : Fin n → Bool} {j : Fin n → Label ℓ} {τ σ δ : ℝ}


def edgeProd (τ : ℝ) (s : Fin n → Bool) (g : Graph n) :=
  ∏ e : Present g, edge τ (s e.1.1) (s e.1.2)

def marks (x : Fin n → Label ℓ) (i : Fin n) := (x i).2

theorem edge_swap (τ : ℝ) (i j : Bool) : edge τ i j = edge τ j i := by
  unfold edge
  ring

theorem edgeProd_word (τ : ℝ) (s : Fin n → Bool) {w : Word n m} (hw : Shows w g) :
    edgeProd τ s g = ∏ i, edge τ (s (w (i,true))) (s (w (i,false))) := by
  obtain ⟨_,c,rfl⟩ := hw
  rw [edgeProd,← c.1.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  cases h : c.2 i <;> simp [word,vertex,h]
  exact edge_swap _ _ _

theorem edgeProd_pos (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (s : Fin n → Bool) (g : Graph n) :
    0 < edgeProd τ s g := prod_pos fun _ _ => hd.trans_le (edge_range hd ht _ _).1

theorem mass_nonneg (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (ht' : |σ| ≤ 1-δ) (f : Slot m → Color) :
    0 ≤ pairMass (interaction τ σ) f :=
  prod_nonneg fun _ _ => mul_nonneg (hd.le.trans (edge_range hd ht _ _).1)
    (hd.le.trans (edge_range hd ht' _ _).1)

theorem simpleAvg_prod (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (ht' : |σ| ≤ 1-δ)
    (m : ℕ) (d : Fin n → ℕ) (s : Fin n → Bool) (j : Fin n → Label ℓ) :
    ∑ g, simpleAvg m d g * (edgeProd τ s g * edgeProd σ (marks j) g) ≤
      pairAvg m d s j τ σ := by
  let J := fun e : Slot m ≃ Stub d => pairMass (interaction τ σ) (tag d s j ∘ e)
  refine le_trans (simpleAvg_le _ J (fun _ => mass_nonneg hd ht ht' _) ?_) ?_
  · intro e g he
    rw [edgeProd_word τ s he,edgeProd_word σ _ he,← prod_mul_distrib]
    rfl
  · unfold pairAvg permutationMass
    exact le_of_eq (congrArg (· / ((size d).factorial:ℝ))
      (sum_congr (by ext; simp) (fun _ _ => rfl)))

theorem pairAvg_nonneg (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (ht' : |σ| ≤ 1-δ)
    (m : ℕ) (d : Fin n → ℕ) (s : Fin n → Bool) (j : Fin n → Label ℓ) :
    0 ≤ pairAvg m d s j τ σ :=
  le_trans (sum_nonneg fun _ _ => mul_nonneg (simpleAvg_nonneg _ _ _)
    (mul_nonneg (edgeProd_pos hd ht _ _).le (edgeProd_pos hd ht' _ _).le))
    (simpleAvg_prod hd ht ht' m d s j)

end GraphClustering.Reference
end
