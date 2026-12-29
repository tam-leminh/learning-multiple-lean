module

public import PairTangent

/-! A single deterministic mesh for all overlaps, in the coordinate tanh h. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}
variable {w : ℝ}


def mesh (ρ : ℝ) (n : ℕ) := range (⌊ρ*√n⌋₊+1)
def node (n j : ℕ) := (j:ℝ)/√n
def symmetricEval (f : ℝ → ℝ) (x : ℝ) := f x + f (-x)

theorem node_nonneg (n j : ℕ) : 0 ≤ node n j := by unfold node; positivity

theorem node_le (hn : 0 < n) (hr : 0 ≤ ρ) {j : ℕ} (hj : j ∈ mesh ρ n) :
    node n j ≤ ρ := by
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [node,div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem node_exists (hn : 0 < n) (hz : |z| ≤ ρ) :
    ∃ j ∈ mesh ρ n, ∃ w, (w = node n j ∨ w = -node n j) ∧
      |w| ≤ ρ ∧ (z-w)^2*(n:ℝ) ≤ 1 := by
  let j := ⌊|z| *√n⌋₊
  have hj : j ∈ mesh ρ n := mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ √n))))
  have h₁ := Nat.floor_le (show 0 ≤ |z| *√n by positivity)
  have h₂ := Nat.lt_floor_add_one (|z| *√n)
  have hh : (|z|-node n j)*√n = |z| *√n-j := by
    rw [sub_mul,node,div_mul_cancel₀ _ (by positivity)]
  have h₃ : (|z|-node n j)^2*(n:ℝ) ≤ 1 := by
    rw [← Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),← mul_pow,hh]
    exact pow_le_one₀ (sub_nonneg.mpr h₁) (by unfold j; linarith)
  have hu := node_le hn ((abs_nonneg _).trans hz) hj
  by_cases h : 0 ≤ z
  · rw [abs_of_nonneg h] at h₃
    exact ⟨j,hj,_,Or.inl rfl,by rw [abs_of_nonneg (node_nonneg _ _)]; exact hu,h₃⟩
  · rw [abs_of_neg (not_le.mp h)] at h₃
    exact ⟨j,hj,_,Or.inr rfl,by rw [abs_neg,abs_of_nonneg (node_nonneg _ _)]; exact hu,
      by convert h₃ using 1; ring⟩

def meshSum (ρ : ℝ) (n : ℕ) (f : ℝ → ℝ) := ∑ j ∈ mesh ρ n, symmetricEval f (node n j)

theorem le_meshSum {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    {j : ℕ} (hj : j ∈ mesh ρ n) (hw : w = node n j ∨ w = -node n j) :
    f w ≤ meshSum ρ n f := by
  have hu : ∀ i ∈ mesh ρ n, 0 ≤ symmetricEval f (node n i) := fun _ _ =>
    add_nonneg (hf _) (hf _)
  refine le_trans (b := symmetricEval f (node n j)) ?_ (single_le_sum hu hj)
  rcases hw with rfl | rfl
  · exact le_add_of_nonneg_right (hf _)
  · exact le_add_of_nonneg_left (hf _)

def meshCost (δ K L : ℝ) := cost δ K * exp (L*(1/δ^2+1/(2*δ)))

theorem cost_pos (hd : 0 < δ) (K : ℝ) : 0 < cost δ K := by
  have h := share_pos hd
  unfold cost
  positivity

theorem pairing_mesh {L : ℝ} (hn : 0 < n) (hl : 0 < l) (hL : (l:ℝ) ≤ L*n)
    (hm : 2*m = l) (hI : Fintype.card I = l)
    (g : I → Color) (hb : Balanced (emp l (hist g)) (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : δ ≤ ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) :
    permutationMass m (interaction τ σ) g ≤ (l.factorial:ℝ)*meshCost δ K L *
      meshSum ρ n (fun x => exp (value ρ m g x)) := by
  obtain ⟨z,hc,hz⟩ := pairing_estimate hl hm hI g hb hd ht hs (hd.trans_le hr) hr' he
  obtain ⟨j,hj,w,hw,hw₁,hw₂⟩ := node_exists hn hc.1
  have h₀ : 0 ≤ L := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hL) (by positivity)
  have h₁ : (l:ℝ)*(z-w)^2 ≤ L :=
    (mul_le_mul_of_nonneg_right hL (sq_nonneg _)).trans (by
      rw [mul_right_comm,mul_assoc]; exact mul_le_of_le_one_right h₀ hw₂)
  have h₂ := value_difference hd hr hr' hl hm hI g hc hw₁
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have hp := cost_pos hd K
  refine hz.trans ?_
  rw [meshCost,← mul_assoc (l.factorial:ℝ),mul_assoc ((l.factorial:ℝ)*cost δ K)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_meshSum (f := fun x => exp (value ρ m g x)) (fun _ => (exp_pos _).le) hj hw)
    (exp_pos _).le)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

end GraphClustering.PairCount
end
