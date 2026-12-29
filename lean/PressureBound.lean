module

public import PressureDominate

/-! The pairing and feature estimates of Lemma 25 at fixed directions and first marks. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.Degree GraphClustering.PairTest
open scoped ENNReal
variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {P : Population ℓ}
variable {d : Fin n → ℕ} {v : Fin n → ℝ}
variable {m : ℕ} {s : Fin n → Bool} {j : Fin n → Label ℓ}
variable {τ σ K L ε γ M : ℝ}
variable {Q : Population ℓ} {b₀ S : ℝ}


def allowed (η : Param ℓ) (Q : Population ℓ) (d : Fin n → ℕ)
    (ε K : ℝ) (j : Fin n → Label ℓ) (t : Fin n → ℝ) :=
  Good η (given Q) d (root t) ε ∧ BalancedSigns d (fun i => (j i).2) K

def retained (η : Param ℓ) (Q : Population ℓ) (d : Fin n → ℕ)
    (ε K : ℝ) (s : Fin n → Bool) (m : ℕ) (τ b : ℝ)
    (v : Fin n → ℝ) (j : Fin n → Label ℓ) (t : Fin n → ℝ) :=
  if allowed η Q d ε K j t then
    ENNReal.ofReal (pairAvg m d s j τ Q.τ * exp (interactionSum v b s j t))
  else 0

theorem postMean_le {F G : (Fin n → Label ℓ) → (Fin n → ℝ) → ℝ≥0∞}
    {u : ℝ} (h : ∀ j t, F j t ≤ ENNReal.ofReal u * G j t) :
    postMean P d F ≤ ENNReal.ofReal u * postMean P d G := by
  rw [postMean,postMean,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm,← lintegral_const_mul' (ENNReal.ofReal u) (G j) ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_mono (h j)) _

structure PairParams (P Q : Population ℓ) (ρ A S δ M : ℝ) : Prop where
  same : Q.η = P.η
  diag : Q = P ∨ ∀ k, 2/3 ≤ second (given Q k)
  pos : 0 < δ
  left : |P.τ| ≤ 1-δ
  right : |Q.τ| ≤ 1-δ
  product : P.τ * Q.τ = ρ
  lo : δ ≤ ρ
  hi : ρ ≤ 1-δ
  subcritical : cg P.η * ρ < 1
  joint : 0 < endpointProduct P.η P.triple Q.triple
  slope_eq : A = slope P.η P.triple Q.triple ρ
  product_eq : S = rawProduct P.η P.triple Q.triple
  lower : 0 < M
  curvature : M ≤ loss P.η P.triple Q.triple A / 2*A^2

theorem PairParams.positive (h : PairParams P Q ρ A S δ M) :
    0 < ρ ∧ ρ < 1 ∧ 0 < A := by
  have hr := h.pos.trans_le h.lo
  exact ⟨hr,h.hi.trans_lt (sub_lt_self _ h.pos),h.slope_eq.symm ▸
    slope_pos hr h.subcritical h.joint⟩

theorem choose_cut (h : PairParams P Q ρ A S δ M)
    (hc : Q = P → (n:ℝ)+3*ε ≤ n*S) (b : ℝ) :
    ∃ b₀ γ, Cut (given P) (given Q) b b₀ γ ∧
      ((given Q = given P ∧ n+3*ε ≤ n*S) ∨ b = b₀) := by
  rcases h.diag with he | he
  · obtain ⟨c,g,ht,_⟩ := cut_exists (Or.inl (congrArg given he)) b
    exact ⟨c,g,ht,Or.inl ⟨congrArg given he,hc he⟩⟩
  · exact ⟨b,0,⟨Or.inr ⟨he,rfl⟩,le_rfl,by simp⟩,Or.inr rfl⟩

theorem postMean_le_mesh [NeZero ℓ] {δ₀ τ₀ B : ℝ} (h : PairParams P Q ρ A S δ M)
    (hδ : 0 < δ₀) (hη : InBox δ₀ R P.η) (he : Admissible P.η τ₀ B P.triple)
    (hg : Good P.η (given P) d v ε) (hs : BalancedSigns d s K)
    (hn : 0 < n) (hl : 0 < size d) (hL : (size d:ℝ) ≤ L*n) (hm : 2*m = size d)
    (ht : Cut (given P) (given Q) b b₀ γ)
    (hc : (given Q = given P ∧ n+3*ε ≤ n*S) ∨ b = b₀) :
    postMean Q d (retained P.η Q d ε K s m P.τ b v) ≤
      ENNReal.ofReal (meshCost δ K L * exp (n*S*(b^2-b₀^2)/2)) *
        ENNReal.ofReal (meshSum ρ n (integrated (given Q) d v ρ b₀)) := by
  obtain ⟨hr,hr',_⟩ := h.positive
  have hQ : InBox δ₀ R Q.η := h.same.symm ▸ hη
  rw [← postMean_mesh hδ hQ hm hn hr.le hr' s b₀ v]
  apply postMean_le
  intro j t
  unfold retained
  split
  · rename_i hj
    exact mesh_domination hn hl hL hm hs hj.2 h.pos h.left h.right h.lo h.hi h.product
      (truncation hδ hη he ht hc s j hg hj.1)
  · exact zero_le

def factorCost (δ K L M : ℝ) := meshCost δ K L * (4*halfCost M)

theorem retained_bound [NeZero ℓ] {δ₀ τ₀ B : ℝ} (h : PairParams P Q ρ A S δ M)
    (hδ : 0 < δ₀) (hη : InBox δ₀ R P.η) (he : Admissible P.η τ₀ B P.triple)
    (he' : Admissible P.η τ₀ B Q.triple)
    (hg : Good P.η (given P) d v ε) (hs : BalancedSigns d s K)
    (hn : 0 < n) (hl : 0 < size d) (hL : (size d:ℝ) ≤ L*n) (hm : 2*m = size d)
    (hc : Q = P → (n:ℝ)+3*ε ≤ n*S) (hε : 0 ≤ ε)
    (hsize : height ρ A*ε ≤ loss P.η P.triple Q.triple A/2*n) (b : ℝ) :
    postMean Q d (retained P.η Q d ε K s m P.τ b v) ≤
      ENNReal.ofReal (factorCost δ K L M * exp (n*S*b^2/2 + height ρ A*ε*b^2)) := by
  obtain ⟨hr,hr',hA⟩ := h.positive
  obtain ⟨b₀,γ,ht,hc'⟩ := choose_cut h hc b
  have hh := postMean_le_mesh h hδ hη he hg hs hn hl hL hm ht hc'
  have hu := pressure_mesh hg (given_laws hδ hη) (given_same_laws hδ hη h.same)
    ht.1 hδ hη he he' hr hr'.le h.subcritical h.joint h.product h.slope_eq hε hn
    hsize h.lower h.curvature
  rw [← h.product_eq] at hu
  refine (hh.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hu) _)).trans ?_
  have hp := meshCost_pos h.pos K L
  have hq := halfCost_pos h.lower
  rw [← ENNReal.ofReal_mul (by positivity),mul_mul_mul_comm,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left ht.2.1 (mul_nonneg (height_pos hr hA).le hε)]

end GraphClustering.Pressure
end
