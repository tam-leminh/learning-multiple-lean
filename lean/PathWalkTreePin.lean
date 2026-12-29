module

public import PathWalkTreeDefs

/-! Sum over prescribed path labels and flags to recover joint graph
expectations. This identity holds even for zero-probability assignments. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree
open Endpoint

variable {n ℓ j : ℕ} {η : Param ℓ} {τ : ℝ}

theorem joint_sum {α : Type*} (s : Finset α)
    (F : α → (Fin n → Label ℓ) → Graph n → ℝ) :
    (∑ i ∈ s, jointAvg η τ (F i)) = jointAvg η τ (fun x g => ∑ i ∈ s, F i x g) := by
  unfold jointAvg edgeAvg
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, sum_comm]
  exact congrArg (_ * ·) (sum_congr rfl fun _ _ => (mul_sum _ _ _).symm)

theorem joint_mul (c : ℝ) (F : (Fin n → Label ℓ) → Graph n → ℝ) :
    c * jointAvg η τ F = jointAvg η τ (fun x g => c * F x g) := by
  unfold jointAvg edgeAvg
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun g _ => ?_
  ring

theorem joint_div (c : ℝ) (F : (Fin n → Label ℓ) → Graph n → ℝ) :
    jointAvg η τ F / c = jointAvg η τ (fun x g => F x g / c) := by
  simp only [jointAvg,edgeAvg,sum_div,mul_div_assoc]

theorem joint_add (F G : (Fin n → Label ℓ) → Graph n → ℝ) :
    jointAvg η τ F + jointAvg η τ G = jointAvg η τ (fun x g => F x g + G x g) := by
  simp only [jointAvg,edgeAvg,mul_add,sum_add_distrib]

theorem joint_congr {F G : (Fin n → Label ℓ) → Graph n → ℝ}
    (h : ∀ x g, Upper g → F x g = G x g) : jointAvg η τ F = jointAvg η τ G := by
  unfold jointAvg edgeAvg
  refine sum_congr rfl fun x _ => congrArg ((∏ i, labelWeight η (x i)) * ·) ?_
  refine sum_congr rfl fun g _ => ?_
  by_cases hp : (∏ a, coin (edgeRate η τ x a) (g a)) = 0
  · rw [hp,zero_mul,zero_mul]
  · rw [h x g (graph_support η τ x g hp)]

variable {V : Type} [Fintype V] [LinearOrder V]

omit [Fintype V] [LinearOrder V] in
private theorem labels_split (v : V → Label ℓ) (a : V → Fin ℓ) (z : V → Bool) :
    v = (fun i => (a i,z i)) ↔ (fun i => (v i).1) = a ∧ (fun i => (v i).2) = z := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem unpin_graph (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (u : V ↪ Fin n)
    (i k : V) (F : (V → Fin ℓ) → (V → Bool) → (↥E → Bool) → ℝ) (T : ℕ → ℕ → ℝ) :
    (∑ a : V → Fin ℓ, ∑ z : V → Bool, ∑ b : ↥E → Bool, F a z b *
      pinned η τ E b (fun v => (a v,z v)) u i k T) =
      jointAvg η τ (fun x g =>
        F (fun v => (x (u v)).1) (fun v => (x (u v)).2) (flags E u g) *
          T (Degree.degree g (u i)) (Degree.degree g (u k))) := by
  simp only [pinned,joint_mul,joint_sum]
  refine joint_congr fun x g _ => ?_
  simp only [labels_split,Function.comp_apply,ite_and,mul_ite,mul_zero]
  rw [sum_eq_single (fun v => (x (u v)).1)]
  · simp only [ite_true]
    rw [sum_eq_single (fun v => (x (u v)).2)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem bit_sort (g : Graph n) (hg : Upper g) (i k : Fin n) :
    bit (g (sortEdge i k)) = (bit (g (i,k)) + bit (g (k,i))) := by
  rcases le_total i k with h|h
  · have hh : g (k,i) ≠ true := fun hv => h.not_gt (hg _ _ hv)
    simp [sortEdge,min_eq_left h,max_eq_right h,bit,hh]
  · have hh : g (i,k) ≠ true := fun hv => h.not_gt (hg _ _ hv)
    simp [sortEdge,min_eq_right h,max_eq_left h,bit,hh]

theorem flag_centered (η : Param ℓ) (x : Fin n → Label ℓ) (g : Graph n)
    (hg : Upper g) (u : Fin (j+1) ↪ Fin n) (a : EdgeAt j) :
    bit (flags (line j) u g a) - baseProb n η (fun v => (x (u v)).1) a =
      centered (fromGraph η g (fun i => (x i).1)) (u a.val.1) (u a.val.2) := by
  simp only [flags,coreEdge,bit_sort _ hg,centered,Matrix.of_apply,fromGraph,baseProb]
  by_cases hm : mean η = 0
  · simp [hm]
  · field_simp

theorem flag_product (η : Param ℓ) (x : Fin n → Label ℓ) (g : Graph n)
    (hg : Upper g) (u : Fin (j+1) ↪ Fin n) :
    (∏ a, (bit (flags (line j) u g a) - baseProb n η (fun v => (x (u v)).1) a)) =
      product (centered (fromGraph η g (fun i => (x i).1))) u := by
  rw [slot_product]
  exact prod_congr rfl fun i _ => flag_centered η x g hg u (pathSlot i)

end GraphClustering.Path.Tree
end

