module

public import NetProbability

/-! Deterministic list counts for every sample size and every input in the fitted box. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.Replicate GraphClustering.Cycle GraphClustering.Inference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}
variable {B₀ l : ℝ}
variable {F : Classes ℓ} {j : ℕ} {p : Info} {levels : ℕ → ℝ} {A : ℝ}


omit [NeZero ℓ] in
theorem Setup.input_count (S : Setup F B) (n j : ℕ) (ξ : Param ℓ) (g : Given) (p : Info) :
    (S.net n ξ g p j).card ≤ Fintype.card (Index ℓ n) := by
  have h := (thin_spec (mul_nonneg (zero_le_one.trans S.diameter) (spacing_pos j).le)
    (entries n ξ (F.weak/2) F.strong B g p (S.radius*spacing j^2))).2.1
  refine (card_le_card (fun x hx => List.mem_toFinset.mpr (h x hx))).trans
    ((List.toFinset_card_le _).trans ?_)
  unfold entries
  exact (List.length_filterMap_le _ _).trans_eq (by rw [Uniform.Ordered.length])

theorem Setup.packed_all (S : Setup F B) :
    ∀ᶠ n : ℕ in atTop, ∀ ξ : Param ℓ, InBox (F.δ/2) (F.R+1) ξ →
      ∀ g p, Packed S n ξ g p := by
  have hw : Window (fun _ => 1) 1 := by
    refine ⟨tendsto_const_nhds,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    rw [sub_self,max_self]
    positivity
  filter_upwards [S.ready hw zero_lt_one le_rfl] with n hh
  exact fun _ hξ => S.packed hh hξ

theorem Setup.total_all (S : Setup F B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (x : Graph n) (g : Given) (p : Info) (j : ℕ),
      j ≤ searchHorizon n →
      ((S.net n (fit F x) g p j).card:ℝ) ≤ K * (1/spacing j)^(dimension ℓ g) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (S.packed_all.and (eventually_gt_atTop 0))
  obtain ⟨D,hD⟩ := (Set.finite_range (fun g => countFactor ℓ g 4)).bddAbove
  let K := max 1 (max D (Fintype.card (Index ℓ N):ℝ))
  refine ⟨K,le_max_left _ _,?_⟩
  intro n x g p j hj
  rcases le_total N n with hn|hn
  · have hh := (hN n hn).1 _ (fit_box F (hN n hn).2 x) g p
    exact (hh.total j hj).trans (mul_le_mul_of_nonneg_right
      ((hD (Set.mem_range_self g)).trans (le_max_of_le_right (le_max_left _ _)))
      (by have := spacing_pos j; positivity))
  have hi : Fintype.card (Index ℓ n) ≤ Fintype.card (Index ℓ N) := by
    rw [grid_size,grid_size]
    gcongr
  have hk : (Fintype.card (Index ℓ N):ℝ) ≤ K := le_max_of_le_right (le_max_right _ _)
  refine (Nat.cast_le.mpr ((S.input_count n j (fit F x) g p).trans hi)).trans
    (hk.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hk)
      (one_le_pow₀ ((one_le_div (spacing_pos j)).mpr (spacing_le j)))))

end GraphClustering.CandidateNet
end
