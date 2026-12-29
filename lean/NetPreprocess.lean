module

public import NetHistogram
public import NetUniform
public import NetWork

/-! A finite sequence of scalar expressions for the histogram and the two vectors of the degree fit. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.Replicate GraphClustering.Cycle GraphClustering.Inference GraphClustering.NetEval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}
variable {B₀ l : ℝ}
variable {F : Classes ℓ} {j : ℕ} {p : Info} {levels : ℕ → ℝ} {A : ℝ}


structure Pre (ℓ n : ℕ) where
  freq : Fin (2*ℓ) → Expr (Fin n)
  weight : Fin ℓ → Expr (NetFit.Input ℓ)
  rate : Fin ℓ → Expr (NetFit.Input ℓ)

def Pre.ops (a : Pre ℓ n) :=
  (∑ i, (a.freq i).ops) + ∑ i, ((a.weight i).ops + (a.rate i).ops)

def Pre.hist (a : Pre ℓ n) (d : Fin n → ℝ) := fun i => (a.freq i).eval d

def Pre.output (a : Pre ℓ n) (F : Classes ℓ) (d : Fin n → ℝ) : Param ℓ :=
  let z := NetFit.fitInput F.δ F.R (a.hist d)
  (fun i => (a.weight i).eval z,fun i => (a.rate i).eval z)

def Pre.Safe (a : Pre ℓ n) (F : Classes ℓ) (d : Fin n → ℝ) :=
  (∀ i, (a.freq i).safe d) ∧
    let z := NetFit.fitInput F.δ F.R (a.hist d)
    ∀ i, (a.weight i).safe z ∧ (a.rate i).safe z

def fitCost (F : Classes ℓ) := NetFit.fitWork ℓ (NetFit.scale F.δ F.R) 1 * 2^(2*(2*ℓ-1)+3)
def fitDegree (ℓ : ℕ) := 2 * (2*ℓ-1) + 3

def bound (ℓ : ℕ) := max (fitDegree ℓ) (Work.exponent ℓ + 1)

def preCost (F : Classes ℓ) := 2*ℓ*(8*ℓ+21) + fitCost F

theorem freq_le (ℓ n : ℕ) :
    2*ℓ * freqWork ℓ n ≤ 2*ℓ*(8*ℓ+21)*(n+1)^(bound ℓ) := by
  have h : 1 ≤ bound ℓ := le_trans (by unfold fitDegree; omega) (le_max_left _ _)
  have hh := Nat.pow_le_pow_right (show 0 < n+1 by omega) h
  rw [pow_one] at hh
  rw [Nat.mul_assoc (2*ℓ)]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul_left _ hh)
  unfold freqWork
  nlinarith

theorem preprocess (F : Classes ℓ) (hn : 0 < n) :
    ∃ a : Pre ℓ n, a.ops ≤ preCost F*(n+1)^bound ℓ ∧
    ∀ x : Graph n, a.Safe F (degreeInput x) ∧ a.output F (degreeInput x) = fit F x := by
  choose f hf using fun k : Fin (2*ℓ) => freq_runs hn k
  obtain ⟨w,r,_,hc,h⟩ := UniformFit.fit_certificate ℓ F.δ F.R hn
  let a : Pre ℓ n := ⟨f,w,r⟩
  refine ⟨a,?_,?_⟩
  · have hh : (∑ i, (f i).ops) ≤ 2*ℓ * freqWork ℓ n := by
      simpa using sum_le_sum (s := univ) (fun i _ => (hf i).2.1)
    rw [preCost,Nat.add_mul]
    refine add_le_add (hh.trans (freq_le ℓ n)) (hc.trans (Nat.mul_le_mul_left _ ?_))
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right
      (by omega) (le_max_left (fitDegree ℓ) _))
  intro x
  have he : a.hist (degreeInput x) = histogram ℓ x := funext fun i => (hf i).2.2.1 x
  have ht := h (a.hist (degreeInput x))
  refine ⟨⟨fun i => (hf i).2.2.2 x,ht.1⟩,ht.2.symm.trans ?_⟩
  rw [he]
  rfl

end GraphClustering.CandidateNet
end
