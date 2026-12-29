module

public import PathTreeSignDefs

/-! The exact independent-sign average for a fixed assignment of flags. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree

variable {j : ℕ}

theorem line_connected (j : ℕ) : CutConnected univ (line j) := by
  refine ⟨univ_nonempty, fun e _ => ⟨mem_univ _,mem_univ _⟩, ?_⟩
  intro s hs hne
  by_contra h
  have he (i : Fin j) : i.castSucc ∈ s ↔ i.succ ∈ s := by
    have h' : ¬((i.castSucc ∈ s ∧ i.succ ∉ s) ∨ (i.succ ∈ s ∧ i.castSucc ∉ s)) :=
      fun h' => h ⟨(i.castSucc,i.succ),mem_image.mpr ⟨i,mem_univ _,rfl⟩,h'⟩
    tauto
  have hall (i : Fin (j+1)) : i ∈ s ↔ 0 ∈ s := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (he i).symm.trans ih
  obtain ⟨v,hv⟩ := hne
  exact hs.2 fun w _ => (hall w).mpr ((hall v).mp hv)

theorem line_product (f : EdgeAt j → ℝ → ℝ) :
    (∑ z : Signs j, ∏ e, f e (sign z e)) / (2:ℝ)^(j+1) =
      ∏ e, (f e 1 + f e (-1))/2 := by
  let g (e : Fin (j+1) × Fin (j+1)) := if h : e ∈ line j then f ⟨e,h⟩ else fun _ => 0
  have h := tree_sign_product (line_connected j) (by simp [line_card]) g
  rw [Fintype.card_fin] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [← prod_attach (line j)]
    refine prod_congr rfl fun e _ => ?_
    simp [g,e.property,sign]
  · rw [← prod_attach (line j)]
    refine prod_congr rfl fun e _ => ?_
    simp [g,e.property]

theorem factor_mean (trace : Bool) (p τ : ℝ) (a : Bool) :
    (factor trace p τ 1 a + factor trace p τ (-1) a) / 2 =
      (if trace then p*(1-p) else τ*p) * coin (1-p) a := by
  cases trace <;> cases a <;> simp [factor,coin,bit] <;> ring

theorem avg_independent (trace : Bool) (p : EdgeAt j → ℝ) (τ : ℝ) (T : Flags j → ℝ) :
    avg trace p τ (fun _ => T) =
    (∏ e, if trace then p e * (1-p e) else τ * p e) *
      ∑ b : Flags j, (∏ e, coin (1-p e) (b e)) * T b := by
  rw [avg,sum_comm,sum_div,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_mul,mul_div_right_comm,← mul_assoc,← prod_mul_distrib]
  congr 1
  exact (line_product (fun e s => factor trace (p e) τ s (b e))).trans
    (prod_congr rfl fun e _ => factor_mean trace _ _ _)

end GraphClustering.Path.Tree
end

