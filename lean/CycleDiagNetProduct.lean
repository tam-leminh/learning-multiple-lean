module

public import CycleDiagNetAssign

/-! Regroup a product over slots by component. Each matrix is counted
once, oriented along the component, while the endpoint vector factors
survive exactly on the two unpaired slots of each path. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag.Pieces
open Finset Matrix

variable {α τ ι : Type*} {m f : α → α} (P : Pieces m f)

theorem prod_slots [Fintype α] (W : α → ℝ) :
    (∏ a, W a) = ∏ c, ∏ i : Fin (P.len c + 1),
      (W (P.slots ⟨c,i,false⟩) * W (P.slots ⟨c,i,true⟩)) := by
  rw [← Equiv.prod_comp P.slots W,Fintype.prod_sigma]
  refine prod_congr rfl fun c _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  ring

variable [DecidableEq α]

private theorem prod_rep_point (t : α → τ) (R : Finset α) (H : τ → Matrix ι ι ℝ)
    (hm : Function.Involutive m) (ht : ∀ a, t (m a) = t a)
    (hR : ∀ a, a ∈ R ↔ m a ∉ R) (hH : ∀ i, (H i).IsSymm)
    (x : α → ι) (a b : α) (hab : m a = b) :
    (if a ∈ R then H (t a) (x a) (x (m a)) else 1) *
      (if b ∈ R then H (t b) (x b) (x (m b)) else 1) = H (t a) (x a) (x b) := by
  subst b
  rw [ht,hm, (hH (t a)).apply (x a) (x (m a))]
  by_cases ha : m a ∈ R
  · simp [hR a,ha]
  · simp [hR a,ha]

theorem prod_representatives [Fintype α] (t : α → τ) (R : Finset α)
    (H : τ → Matrix ι ι ℝ) (hm : Function.Involutive m) (ht : ∀ a, t (m a) = t a)
    (hR : ∀ a, a ∈ R ↔ m a ∉ R) (hH : ∀ i, (H i).IsSymm)
    (y : P.Labels ι) :
    (∏ a ∈ R, H (t a) (P.place y a) (P.place y (m a))) =
      ∏ c, ∏ i : Fin (P.len c + 1),
        H (t (P.slots ⟨c,i,false⟩)) (y c i.castSucc) (y c i.succ) := by
  have hr : univ.filter (fun a => a ∈ R) = R := by ext; simp
  rw [← hr,prod_filter,P.prod_slots]
  refine prod_congr rfl fun c _ => prod_congr rfl fun i _ => ?_
  rw [prod_rep_point t R H hm ht hR hH _ _ _ (P.mate c i),place_in,place_out]

omit [DecidableEq α] in
theorem first_iff (hf : Function.Involutive f) (c : P.C) :
    f (P.slots ⟨c,0,false⟩) = P.slots ⟨c,0,false⟩ ↔ P.loop c = false := by
  refine ⟨?_, P.first c⟩
  intro h
  cases hc : P.loop c with
  | false => rfl
  | true =>
    have hv := congrArg f (P.wrap c hc)
    rw [hf,h] at hv
    exact (P.slot_orientation_ne c _ _ hv).elim

omit [DecidableEq α] in
theorem last_iff (c : P.C) :
    f (P.slots ⟨c,Fin.last (P.len c),true⟩) = P.slots ⟨c,Fin.last (P.len c),true⟩ ↔
      P.loop c = false := by
  refine ⟨?_, P.last c⟩
  intro h
  cases hc : P.loop c with
  | false => rfl
  | true =>
    rw [P.wrap c hc] at h
    exact (P.slot_orientation_ne c _ _ h.symm).elim

private theorem prod_chain_ends (hf : Function.Involutive f) (X : α → ℝ) (c : P.C) :
    (∏ i : Fin (P.len c + 1), ((if f (P.slots ⟨c,i,false⟩) = P.slots ⟨c,i,false⟩ then
      X (P.slots ⟨c,i,false⟩) else 1) * (if f (P.slots ⟨c,i,true⟩) = P.slots ⟨c,i,true⟩ then
      X (P.slots ⟨c,i,true⟩) else 1))) =
      if P.loop c then 1 else X (P.slots ⟨c,0,false⟩) *
        X (P.slots ⟨c,Fin.last (P.len c),true⟩) := by
  have hn (i : Fin (P.len c)) :
      f (P.slots ⟨c,i.succ,false⟩) ≠ P.slots ⟨c,i.succ,false⟩ := by
    intro h
    have hv := congrArg f (P.step c i)
    rw [hf,h] at hv
    exact P.slot_orientation_ne c _ _ hv
  have hn' (i : Fin (P.len c)) :
      f (P.slots ⟨c,i.castSucc,true⟩) ≠ P.slots ⟨c,i.castSucc,true⟩ := by
    rw [P.step]
    exact (P.slot_orientation_ne c _ _).symm
  rw [prod_mul_distrib,Fin.prod_univ_succ,Fin.prod_univ_castSucc
    (fun i : Fin (P.len c + 1) => if f (P.slots ⟨c,i,true⟩) = P.slots ⟨c,i,true⟩ then
      X (P.slots ⟨c,i,true⟩) else 1)]
  cases hc : P.loop c <;> simp [hn,hn',P.first_iff hf,P.last_iff,hc]

theorem prod_endpoints [Fintype α] (hf : Function.Involutive f)
    (t : α → τ) (X : τ → ι → ℝ) (y : P.Labels ι) :
    (∏ a, if f a = a then X (t a) (P.place y a) else 1) =
      ∏ c, if P.loop c then 1 else X (t (P.slots ⟨c,0,false⟩)) (y c 0) *
        X (t (P.slots ⟨c,Fin.last (P.len c),true⟩)) (y c (Fin.last (P.len c+1))) := by
  rw [P.prod_slots]
  refine prod_congr rfl fun c _ => ?_
  rw [P.prod_chain_ends hf (fun a => X (t a) (P.place y a)) c, P.place_in, P.place_out,
    Fin.castSucc_zero, Fin.succ_last]

end GraphClustering.Cycle.Diag.Pieces
end

