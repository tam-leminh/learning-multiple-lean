module

public import NetWorkMachine

/-! An explicit polynomial envelope for the arithmetic and list operations. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.Cube GraphClustering.NetEval
open scoped Topology Classical
namespace GraphClustering.CandidateNet.Work

variable {ℓ n a b C D : ℕ} {f g : ℕ → ℕ}


def Cap (C a : ℕ) (f : ℕ → ℕ) := ∀ n, f n ≤ C * (n+1)^a

theorem Cap.const (C a : ℕ) : Cap C a (fun _ => C) := by
  intro n
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem Cap.relax (h : Cap C a f) (ha : a ≤ b) : Cap C b f := by
  intro n
  exact (h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ha))

theorem Cap.add (hf : Cap C a f) (hg : Cap D a g) :
    Cap (C+D) a (fun n => f n + g n) := by
  intro n
  rw [Nat.add_mul]
  exact add_le_add (hf n) (hg n)

theorem Cap.mul (hf : Cap C a f) (hg : Cap D b g) :
    Cap (C*D) (a+b) (fun n => f n * g n) := by
  intro n
  exact (Nat.mul_le_mul (hf n) (hg n)).trans_eq (by rw [pow_add]; ring)

theorem Cap.scaled (hf : Cap C a f) (D : ℕ) :
    Cap (D*C) a (fun n => D * f n) := by
  intro n
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left D (hf n)

theorem Cap.times (hf : Cap C a f) (D : ℕ) :
    Cap (C*D) a (fun n => f n * D) := by
  intro n
  exact (Nat.mul_le_mul_right D (hf n)).trans_eq (by ring)

def meshFactor (ℓ : ℕ) := 2^ℓ * 2^ℓ * 2

theorem mesh_cap (ℓ : ℕ) : Cap (meshFactor ℓ) (2*ℓ+1) (meshSize ℓ) := by
  intro n
  unfold meshSize meshFactor
  have h : (2*n+1)^ℓ ≤ (2*(n+1))^ℓ := Nat.pow_le_pow_left (by omega) _
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h h))).trans_eq ?_
  rw [mul_pow,two_mul,pow_add,pow_add,pow_one]
  ring

theorem approx_cap (ℓ : ℕ) : Cap (approxOps ℓ 0) 9 (approxOps ℓ) := by
  intro n
  unfold approxOps
  simp only [zero_add,one_pow,mul_one]
  exact le_of_eq (by ring)

theorem row_cap (ℓ : ℕ) : Cap (rowBound ℓ 0) 9 (rowBound ℓ) := by
  have h₁ : Cap (strengthOps ℓ 0) 9 (strengthOps ℓ) :=
    ((approx_cap ℓ).scaled 3).add (Cap.const 64 9)
  have h₂ := (Cap.const (2 * (1 + massOps ℓ + 3) + 2 * guardOps ℓ) 9).add (h₁.scaled 2)
  have h₃ := (h₂.add (Cap.const (2 * pointOps ℓ) 9)).add (Cap.const (2 * covOps ℓ) 9)
  have h₄ := h₃.add (Cap.const (ℓ * (2 * pointOps ℓ + 2 * pointOps ℓ)) 9)
  exact (h₄.add (Cap.const (8*ℓ) 9)).add (Cap.const 24 9)

def coefficient (ℓ : ℕ) :=
  6 + (1 + meshFactor ℓ * (rowBound ℓ 0 + 8)) +
    (1 + meshFactor ℓ * (meshFactor ℓ * (2 * sepOps ℓ + 8) + 9)) +
    meshFactor ℓ * (2*ℓ + 8) + 16

def exponent (ℓ : ℕ) := max (2*ℓ + 10) (4*ℓ + 2)

theorem work_polynomial (ℓ : ℕ) : Cap (coefficient ℓ) (exponent ℓ) (workBound ℓ) := by
  have h := mesh_cap ℓ
  have h₁ := h.mul ((row_cap ℓ).add (Cap.const 8 9))
  have h₂ := h.mul ((h.times (2 * sepOps ℓ + 8)).add (Cap.const 9 (2*ℓ + 1)))
  have h₃ := h.times (2*ℓ + 8)
  have p : 2*ℓ+1+9 ≤ exponent ℓ := by unfold exponent; omega
  have q : 2*ℓ+1+(2*ℓ+1) ≤ exponent ℓ := by unfold exponent; omega
  have r : 2*ℓ+1 ≤ exponent ℓ := by omega
  have h₄ := (Cap.const 6 _).add ((Cap.const 1 _).add (h₁.relax p))
  have h₅ := h₄.add ((Cap.const 1 _).add (h₂.relax q))
  exact (h₅.add (h₃.relax r)).add (Cap.const 16 _)

theorem Sized.polynomial {c : Machine ℓ} (h : Sized c n) (x : Args ℓ) :
    c.work x ≤ coefficient ℓ * (n+1)^exponent ℓ :=
  (h.cost x).trans (work_polynomial ℓ n)

end GraphClustering.CandidateNet.Work
end
