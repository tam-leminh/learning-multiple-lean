module

public import UniformWalkDraw
public import UniformColorsSetup
public import UniformPathDP
public import GraphSweepCost

/-! An arithmetic generator for the fitted finite-bit path matrix. The
loop sizes are derived from n and the fixed design parameters. -/

@[expose] public section
namespace GraphClustering.UniformWalk

open Degree
variable {ℓ n j k L d p : ℕ} {δ R : ℝ}

structure Program (ℓ n j k L : ℕ) where
  pre : Pre ℓ n j
  colors : UniformColors.Program n L (n^k) n
  dp : UniformPathDP.Program n L (n^k)

/-- The generator uses only integer indices. In particular its arithmetic
expressions do not depend on any input graph, fitted rate or seed. -/
def generate (ℓ n j k L : ℕ) [NeZero ℓ] (hd : 0 < d) : Program ℓ n j k L :=
  ⟨prepare ℓ n j hd, UniformColors.generate n L (n^k) n, UniformPathDP.generate n L (n^k)⟩

namespace Program
variable (A : Program ℓ n j k L) (δ R : ℝ) (g : Graph n) (t : ℝ)
  (z : Path.Raw.Words n j) (b : Path.Color.Bits n L (n^k) n)

noncomputable def run : Path.Mat n :=
  A.dp.run (A.pre.matrix δ R g z) (A.colors.eval b) t

def Safe : Prop := A.pre.Safe δ R g z ∧ A.colors.Safe b ∧
  A.dp.Safe (A.pre.matrix δ R g z) (A.colors.eval b) t

/-- This includes the scalar setup for the two loop sizes and both
families of input bits. Posterior registers are shared across all t. -/
noncomputable def work : ℕ :=
  UniformColors.setupWork n k + A.pre.work + A.colors.work + A.dp.work
end Program

theorem generate_correct [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) (hn : 0 < n)
    (g : Graph n) (t : ℝ) (z : Path.Raw.Words n j) (b : Path.Color.Bits n L (n^k) n) :
    let A := generate ℓ n j k L (NetFit.scale_pos δ R)
    let f := UniformFit.fit (ℓ := ℓ) δ R n
    A.Safe δ R g t z b ∧ A.pre.fit δ R g = f (histogram ℓ g) ∧
    A.run δ R g t z b = Path.Color.approximate (Path.Raw.data f g z) (Path.Color.bitDraws b) t := by
  intro A f
  obtain ⟨hs,hf,hm⟩ := prepare_correct hδ hR hbox hn g z
  refine ⟨⟨hs, UniformColors.generate_safe b,UniformPathDP.generate_safe _ _ _⟩,hf,?_⟩
  change (UniformPathDP.generate n L (n^k)).run
    ((prepare ℓ n j (NetFit.scale_pos δ R)).matrix δ R g z)
    ((UniformColors.generate n L (n^k) n).eval b) t = _
  rw [hm,UniformColors.generate_eval]
  exact UniformPathDP.run_eq _ _ _

def bound (ℓ d j k p n : ℕ) :=
  (17+2*k)*(n+1)^2 + preBound ℓ d j n + 87*n^p + (1000*n^p + 2*n^2)

theorem generate_bound (ℓ j : ℕ) [NeZero ℓ] (hd : 0 < d) (hn : 0 < n)
    (hp : Path.Color.BitProgram n L k p) :
    (generate ℓ n j k L hd).work ≤ bound ℓ d j k p n :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (UniformColors.setup_bound n k)
    (prepare_bound ℓ j hd hn)) (UniformColors.work_poly hp)) (UniformPathDP.work_poly_all hp)

open GraphSweepCost in
theorem polynomial (ℓ d j k p : ℕ) : ∃ a b : ℕ, ∀ n, bound ℓ d j k p n ≤ a*(n+1)^b := by
  have hpre : Poly (fun n _ => preBound ℓ d j n) :=
    ((((const (UniformDyadic.passBound d ℓ 1)).mul (rows.pow (2*(2*ℓ-1)+15))).add
      (rows.mul ((((const 7).mul ((rows.pow j).pow 3)).add (const 6)).add
        ((rows.pow j).pow 3)))).add (const (ℓ*4+1))).add
      ((rows.mul rows).mul (((const 2).mul rows).add (const 11)))
  have h : Poly (fun n _ => bound ℓ d j k p n) :=
    ((((const (17+2*k)).mul ((rows.add (const 1)).pow 2)).add hpre).add
      ((const 87).mul (rows.pow p))).add
      (((const 1000).mul (rows.pow p)).add ((const 2).mul (rows.pow 2)))
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun n => h n 0⟩

end GraphClustering.UniformWalk
