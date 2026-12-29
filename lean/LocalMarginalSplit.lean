module

public import LocalMarginalProduct

/-! Reindex an independent product over two disjoint sets of coordinates
and integrate away the unused coordinates. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree
open scoped Classical
namespace GraphClustering.LocalLaw

variable {I J K B : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [Fintype B]

theorem sum_reindex (e : (I ⊕ K) ≃ J) (w : J → B → ℝ)
    (F : (I → B) → (K → B) → ℝ) :
    (∑ y : J → B, (∏ j, w j (y j)) *
      F (fun i => y (e (.inl i))) (fun k => y (e (.inr k)))) =
    ∑ x : I → B, (∏ i, w (e (.inl i)) (x i)) *
      ∑ z : K → B, (∏ k, w (e (.inr k)) (z k)) * F x z := by
  let a := (e.symm.arrowCongr (Equiv.refl B)).trans (Equiv.sumArrowEquivProdArrow I K B)
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv a
  intro y
  rw [← e.prod_comp (fun j => w j (y j)), Fintype.prod_sum_type, mul_assoc]
  rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
def completeEmbedding (f : I ↪ J) :
    (I ⊕ ↥((Set.range f)ᶜ : Set J)) ≃ J :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range f))

theorem sum_restrict (f : I ↪ J) (w : J → B → ℝ)
    (hw : ∀ j, ∑ a, w j a = 1) (F : (I → B) → ℝ) :
    (∑ y : J → B, (∏ j, w j (y j)) * F (y ∘ f)) =
    ∑ x : I → B, (∏ i, w (f i) (x i)) * F x := by
  let e := completeEmbedding f
  refine (sum_reindex e w (fun x _ => F x)).trans ?_
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, product_total (w := fun k => w (e (.inr k))) (fun k => hw _), one_mul]
  rfl

end GraphClustering.LocalLaw
end

