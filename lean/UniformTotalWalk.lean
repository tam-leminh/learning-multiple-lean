module

public import UniformTotal
public import UniformWalk
public import UniformRate

/-! At every dimension charge the cutoff comparison and even a complete
zero matrix. The budget includes forming the candidate matrix from the
path output and the two supplied arrays of endpoint values. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.UniformTotal.Walk

open UniformDesign UniformWalk Degree

def board (N n : ℕ) (q : N ≤ n → Result (Path.Mat n)) : Result (Path.Mat n) :=
  let r := branch N n 0 q
  ⟨r.value,r.safe,r.work + n*n⟩

def budget (a b N n : ℕ) := (2*N+11+a+7+7)*(n+1)^(max (b+1) 2)

theorem board_bound (N n a b : ℕ) (q : N ≤ n → Result (Path.Mat n))
    (X : Path.Mat n) (f : ℕ)
    (h : ∀ e, (q e).safe ∧ (q e).value = X ∧ (q e).work ≤ a*(n+1)^b ∧ f ≤ (q e).work) :
    let r := board N n q
    r.safe ∧ r.work + rawWork n ≤ budget a b N n ∧
      r.value = (if N ≤ n then X else 0) ∧ (N ≤ n → f ≤ r.work) := by
  obtain ⟨hs,hx,hw⟩ := UniformTotal.bound (A := a) N n 0 b 0 q X
    (fun e => ⟨(h e).1,(h e).2.1,(h e).2.2.1⟩)
  have h₁ : (branch N n 0 q).work ≤ (2*N+11+a)*(n+1)^(b+1) := hw
  have h₂ : n*n ≤ rawWork n := by rw [raw_cost]; omega
  have h₃ := with_raw ((Nat.add_le_add_left h₂ _).trans (with_raw h₁))
  rw [max_assoc,max_self] at h₃
  refine ⟨hs,h₃,hx,fun e => ?_⟩
  have h₄ := (h e).2.2.2
  simp only [board,branch,dite_eq_left e]
  omega

variable (N ℓ n j k L : ℕ) (g : Graph n) (t : ℝ) (z : Path.Raw.Words n j)
    (u : Path.Color.Bits n L (n^k) n)

/-- Supply the coordinates of the known law, without precomputing any
values of the exponential function. -/
def known (η : Param ℓ) : Result (Path.Mat n) :=
  board N n fun _ =>
    let A := Rate.generate ℓ n j k L
    ⟨A.run η g t z u,A.Safe η g t z u,A.work⟩

def fitted [NeZero ℓ] {s : ℕ} (hs : 0 < s) (δ R : ℝ) : Result (Path.Mat n) :=
  board N n fun _ =>
    let A := UniformWalk.generate ℓ n j k L hs
    ⟨A.run δ R g t z u,A.Safe δ R g t z u,A.work⟩

end GraphClustering.UniformTotal.Walk
end
