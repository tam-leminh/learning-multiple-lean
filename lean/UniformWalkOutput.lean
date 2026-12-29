module

public import UniformWalkProgram
public import UniformWalkProbability

/-! Link the generated path matrix to the candidate matrix in the
statistical event, and account for the setup and both sources of bits. -/

@[expose] public section
namespace GraphClustering.UniformWalk

open Degree Filter
variable {ℓ n j k L m : ℕ}

/-- Loop lengths obtained arithmetically before the random bits are read. -/
def Setup (n k L : ℕ) (B : ℝ) : Prop :=
  UniformColors.Cutoff.run n B = L ∧
  (UniformColors.Cutoff.program n).eval (fun _ => B) = (L : ℝ) ∧
  (UniformColors.repetitions n k).eval (fun _ => B) = ((n^k : ℕ):ℝ) ∧
  (UniformColors.Cutoff.program n).safe (fun _ => B) ∧
  (UniformColors.repetitions n k).safe (fun _ => B)

theorem setup (k : ℕ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, Setup n k (Path.Basis.walkCutoff n B) B := by
  filter_upwards [UniformColors.setup k B] with n h
  obtain ⟨a,b,c,d,e,_⟩ := h
  exact ⟨a,b,c,d,e⟩

/-- Number of independent fair bits for a single graph. -/
def bits (n j k L : ℕ) :=
  n * UniformBits.width ((n^j)^3) + UniformColors.seedSize n L (n^k) n

theorem bits_eq (n j k L : ℕ) : bits n j k L = Path.Raw.flips n j k L := by
  rw [bits,UniformBits.width_eq,UniformColors.seed_eq]
  rfl

theorem bits_le (A : Program ℓ n j k L) : bits n j k L ≤ A.work := by
  have hp : n * UniformBits.width ((n^j)^3) ≤ A.pre.work := by
    have := Nat.mul_le_mul_left n (Nat.le_add_left
      (UniformBits.width ((n^j)^3)) A.pre.seed.cost)
    unfold Pre.work
    omega
  have hc : UniformColors.seedSize n L (n^k) n ≤ A.colors.work :=
    Nat.le_add_right _ _
  rw [bits, Program.work]
  omega

/-- The two arrays here are inputs indexed by vertex. -/
noncomputable def raw (X : Path.Mat n) (u v : Fin n → ℝ) : Path.Mat n :=
  Matrix.of fun i l => (UniformRaw.assemble i l).eval ![u i,v i,X i l,v l]

theorem raw_safe (i l : Fin n) (x : Fin 4 → ℝ) : (UniformRaw.assemble i l).safe x := by
  simp [UniformRaw.assemble, NetEval.Expr.safe, apply_ite]

def rawWork (n : ℕ) := ∑ i : Fin n, ∑ l : Fin n, (UniformRaw.assemble i l).ops

theorem raw_cost (n : ℕ) : rawWork n = n*n*7 := by
  simp [rawWork, UniformRaw.assemble_ops, Nat.mul_assoc]

/-- Any path algorithm agreeing with the finite-bit approximant gives
exactly the matrices used in all four simultaneous estimates. -/
theorem raw_eq {X : ℝ → Path.Mat n} {s : Path.Data n} {C : Path.Color.Draws n L m}
    (hX : ∀ t, X t = Path.Color.approximate s C t) (e : Path.Candidate) :
    raw (X e.t) (e.g ∘ Path.degree s) (e.h ∘ Path.degree s) = Path.Approx.raw s C e := by
  ext i l
  rw [hX]
  simp only [raw,Matrix.of_apply,UniformRaw.assemble_eval]
  rfl

/-- The extra cost of forming the candidate matrix does not depend on
the values of the two supplied arrays. -/
theorem with_raw {w a b : ℕ} (h : w ≤ a*(n+1)^b) :
    w + rawWork n ≤ (a+7)*(n+1)^(max b 2) := by
  rw [Nat.add_mul, raw_cost]
  apply Nat.add_le_add
  · exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  rw [Nat.mul_comm _ 7, ← sq]
  exact Nat.mul_le_mul_left 7 ((Nat.pow_le_pow_left (Nat.le_succ n) 2).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

end GraphClustering.UniformWalk
