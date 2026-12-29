module

public import UniformWalkKnownDraw
public import UniformWalk

/-! The known-parameter arithmetic program. The integer generator is
independent of the supplied degree law and of its fixed exponentials. -/

@[expose] public section
namespace GraphClustering.UniformWalk.Known

open Degree
variable {ℓ n j k L p : ℕ} {η : Param ℓ} {δ R : ℝ}

structure Program (ℓ n j k L : ℕ) where
  pre : Pre ℓ n j
  colors : UniformColors.Program n L (n^k) n
  dp : UniformPathDP.Program n L (n^k)

def generate (ℓ n j k L : ℕ) : Program ℓ n j k L :=
  ⟨prepare ℓ n j, UniformColors.generate n L (n^k) n, UniformPathDP.generate n L (n^k)⟩

namespace Program
variable (A : Program ℓ n j k L) (η : Param ℓ) (r : Fin ℓ → ℝ) (g : Graph n) (t : ℝ)
  (z : Path.Raw.Words n j) (b : Path.Color.Bits n L (n^k) n)

noncomputable def run : Path.Mat n :=
  A.dp.run (A.pre.matrix η r g z) (A.colors.eval b) t

def Safe : Prop := A.pre.Safe η r g z ∧ A.colors.Safe b ∧
  A.dp.Safe (A.pre.matrix η r g z) (A.colors.eval b) t

noncomputable def work : ℕ :=
  UniformColors.setupWork n k + A.pre.work + A.colors.work + A.dp.work
end Program

theorem bits_le (A : Program ℓ n j k L) : bits n j k L ≤ A.work := by
  have hp : n * UniformBits.width ((n^j)^3) ≤ A.pre.work := by
    have h := Nat.mul_le_mul_left n (Nat.le_add_left
      (UniformBits.width ((n^j)^3)) ((∑ i, (A.pre.prob i).ops) + A.pre.seed.cost +
        (∑ i, (A.pre.pick i).ops) + A.pre.aux.ops))
    unfold Pre.work
    omega
  have hc : UniformColors.seedSize n L (n^k) n ≤ A.colors.work :=
    Nat.le_add_right _ _
  rw [bits, Program.work]
  omega

theorem generate_correct [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n)
    (g : Graph n) (t : ℝ) (z : Path.Raw.Words n j) (b : Path.Color.Bits n L (n^k) n) :
    let A := generate ℓ n j k L
    A.Safe η (fixed η) g t z b ∧ A.run η (fixed η) g t z b =
      Path.Color.approximate (Path.Raw.data (fun _ => η) g z) (Path.Color.bitDraws b) t := by
  intro A
  obtain ⟨hs,hm⟩ := prepare_correct hδ hη hn g z
  refine ⟨⟨hs, UniformColors.generate_safe b,UniformPathDP.generate_safe _ _ _⟩,?_⟩
  change (UniformPathDP.generate n L (n^k)).run
    ((prepare ℓ n j).matrix η (fixed η) g z) ((UniformColors.generate n L (n^k) n).eval b) t = _
  rw [hm,UniformColors.generate_eval]
  exact UniformPathDP.run_eq _ _ _

def bound (ℓ j k p n : ℕ) :=
  (17+2*k)*(n+1)^2 + preBound ℓ j n + 87*n^p + (1000*n^p + 2*n^2)

theorem generate_bound (ℓ j : ℕ) (hp : Path.Color.BitProgram n L k p) :
    (generate ℓ n j k L).work ≤ bound ℓ j k p n :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (UniformColors.setup_bound n k)
    (prepare_bound ℓ j n)) (UniformColors.work_poly hp)) (UniformPathDP.work_poly_all hp)

open GraphSweepCost in
theorem polynomial (ℓ j k p : ℕ) : ∃ a b : ℕ, ∀ n, bound ℓ j k p n ≤ a*(n+1)^b := by
  have hc : Poly (fun n _ => UniformDyadic.degreeCost n) :=
    (rows.mul (((rows.mul (const (1+1))).add (const 1)).add (const 1))).add (const 1)
  have hr : Poly (fun n _ => rowBound ℓ (n^2)) :=
    ((const (ℓ+1)).mul (((rows.pow 2).mul ((rows.pow 2).add (const 5))).add
      (const 8))).add (const 1)
  have hs : Poly (fun n _ => step ℓ n) :=
    (((((const 2).mul (rows.pow 2)).add (const 1)).add (const 1)).add hr).add (const 1)
  have hq := (const ℓ).mul ((((rows.pow 2).add (const 1)).mul hs).add (const 1))
  have hw := (((hq.add (((const 7).mul ((rows.pow j).pow 3)).add (const 6))).add
    (const (ℓ * UniformDyadic.selectCost ℓ))).add (const (8*ℓ+3))).add ((rows.pow j).pow 3)
  have hpre : Poly (fun n _ => preBound ℓ j n) :=
    (((rows.mul hc).add (rows.mul hw)).add (const (ℓ*4+1))).add
      ((rows.mul rows).mul (((const 2).mul rows).add (const 11)))
  have h : Poly (fun n _ => bound ℓ j k p n) :=
    ((((const (17+2*k)).mul ((rows.add (const 1)).pow 2)).add hpre).add
      ((const 87).mul (rows.pow p))).add
      (((const 1000).mul (rows.pow p)).add ((const 2).mul (rows.pow 2)))
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun n => h n 0⟩

end GraphClustering.UniformWalk.Known
