module

public import PathWalkTreeDefs
public import PathWalkBase

/-! Split a segment into the length-zero diagonal term and the positive
length injective walks. In a trace the reverse walk has the same coefficient
and the same product of centred entries. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree
open scoped Classical
namespace GraphClustering.Path.Tree

variable {n ℓ L : ℕ}

theorem sum_segments (F : Walk.Seg n L → ℝ) (D : Fin n → ℝ)
    (P : (j : ℕ) → (Fin (j+2) ↪ Fin n) → ℝ)
    (h₀ : ∀ u : Fin 1 ↪ Fin n, F ⟨0,u⟩ = D (u 0))
    (hP : ∀ j : Fin L, ∀ u : Fin (j.val+2) ↪ Fin n, F ⟨j.succ,u⟩ = P j.val u) :
    (∑ s, F s) = (∑ i, D i) + ∑ j ∈ range L, ∑ u, P j u := by
  rw [Fintype.sum_sigma, Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => sum_congr rfl fun u _ => hP j u)
  have hb : Function.Bijective (fun u : Fin 1 ↪ Fin n => u 0) := by
    constructor
    · intro u v huv
      apply Function.Embedding.ext
      intro i
      rw [Subsingleton.elim i 0]
      exact huv
    · intro i
      exact ⟨⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩,rfl⟩
  exact Fintype.sum_bijective _ hb _ _ h₀

theorem treeObservable_open (η : Param ℓ) (e f : Candidate) (L : ℕ)
    (x : Fin n → Label ℓ) (g : Graph n) :
    treeObservable η e f L false x g =
      (∑ s : Walk.Seg n L, Walk.weight η x g e.t s * Walk.coeff (Degree.degree g) e s *
        (Walk.coeff (Degree.degree g) f s * vertexSign (x (Walk.start s)).2 *
          vertexSign (x (Walk.stop s)).2)) / n := by
  unfold treeObservable
  symm
  apply congrArg (· / (n:ℝ))
  apply sum_segments
  · intro u
    have hv : vertexSign (x (u 0)).2 * vertexSign (x (u 0)).2 = 1 := by
      cases h : (x (u 0)).2 <;> norm_num [vertexSign]
    have hw : Walk.weight (L := L) η x g e.t ⟨0,u⟩ = 1 := by
      change e.t ^ 0 * product (j := 0) _ u = 1
      simp [product]
    rw [hw,one_mul]
    change e.g (Degree.degree g (u 0)) *
      (f.g (Degree.degree g (u 0)) * vertexSign (x (u 0)).2 * vertexSign (x (u 0)).2) = _
    rw [mul_assoc (f.g _), hv, mul_one]
  · intro j u
    simp only [Walk.weight,Walk.coeff,Walk.start,Walk.stop,Fin.val_succ,Nat.succ_ne_zero,
      ite_false,treePiece,gain,Bool.false_eq_true,ends]
    ring

theorem treeObservable_trace (η : Param ℓ) (e f : Candidate) (L : ℕ)
    (x : Fin n → Label ℓ) (g : Graph n) :
    treeObservable η e f L true x g =
      (∑ s : Walk.Seg n L, Walk.weight η x g e.t s * Walk.coeff (Degree.degree g) e s *
        (Walk.weight η x g f.t s * Walk.coeff (Degree.degree g) f s)) / n := by
  unfold treeObservable
  symm
  apply congrArg (· / (n:ℝ))
  apply sum_segments
  · intro u
    have hw (t : ℝ) : Walk.weight (L := L) η x g t ⟨0,u⟩ = 1 := by
      change t ^ 0 * product (j := 0) _ u = 1
      simp [product]
    rw [hw,hw,one_mul,one_mul]
    rfl
  · intro j u
    simp only [Walk.weight,Walk.coeff,Walk.start,Walk.stop,Fin.val_succ,Nat.succ_ne_zero,
      ite_false,treePiece,gain,ite_true,ends,mul_pow]
    ring

end GraphClustering.Path.Tree
end

