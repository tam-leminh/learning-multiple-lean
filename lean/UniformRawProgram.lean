module

public import UniformRawStage
public import UniformRawNormalize
public import UniformPathDPCorrect
public import UniformColors
public import GraphSweepCost

/-! Composition of the fitted degree pass, binary colors, path recurrence,
endpoint multiplication and guarded normalization. These are fixed stages.
Each reads previously computed arrays, which may be shared between outputs. -/

@[expose] public section
namespace GraphClustering.UniformRaw

open Degree Inference GraphSample
variable {ℓ n L R K P : ℕ}

structure Program (ℓ n L R : ℕ) where
  setup : Stage ℓ n
  colors : UniformColors.Program n L R n
  dp : UniformPathDP.Program n L R
  finish : Normalize n

def generate (ℓ n L R : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) : Program ℓ n L R :=
  ⟨stage ℓ n hd, UniformColors.generate n L R n, UniformPathDP.generate n L R, normalize n⟩

/-- All bits, including those not needed after a successful rejection test. -/
def seedSize (n L R : ℕ) := n * UniformBits.width (n^3) + UniformColors.seedSize n L R n

theorem seed_eq (n L R : ℕ) :
    seedSize n L R = BitPosterior.bitCount 1 n + Path.Color.bitCount n L R n := by
  rw [seedSize,UniformBits.width_eq,UniformColors.seed_eq,BitPosterior.bitCount,one_mul]

noncomputable section
namespace Program

variable (a : Program ℓ n L R) (F : Classes ℓ) (g : Graph n) (z : BitPosterior.Words n)
    (b : Path.Color.Bits n L R n) (e : Triple ℓ)

def paths := a.dp.run (a.setup.matrix F g z) (a.colors.eval b) e.2.2

def raw := a.setup.raw F g z e (a.paths F g z b e)

def run := a.finish.run (a.raw F g z b e)

def Safe :=
  a.setup.Safe F g z e (a.paths F g z b e) ∧ a.colors.Safe b ∧
  a.dp.Safe (a.setup.matrix F g z) (a.colors.eval b) e.2.2 ∧ a.finish.Safe (a.raw F g z b e)

def work := a.setup.work + a.colors.work + a.dp.work + a.finish.work

end Program

def budget (F : Classes ℓ) (n P : ℕ) :=
  stageBound ℓ (NetFit.scale F.δ F.R) n + 87*n^P + (1000*n^P + 2*n^2) + normalizeBound n

open GraphSweepCost (Poly const rows)

theorem stage_poly (ℓ d : ℕ) : Poly (fun n _ => stageBound ℓ d n) := by
  have h := (const (UniformDyadic.passBound d ℓ 1)).mul (rows.pow (2*(2*ℓ-1)+15))
  have s := const (ℓ*4+1)
  have a := (rows.mul rows).mul (((const 2).mul rows).add (const 11))
  exact (((h.add s).add (((const 2).mul rows).mul s)).add a).add ((rows.mul rows).mul (const 7))

theorem normalize_poly : Poly (fun n _ => normalizeBound n) := by
  have h := (((rows.mul (const 4)).add (const 1)).add (const 1))
  have a := (((rows.mul h).add (const 1)).add (((const 2).mul rows).add (const 1))).add (const 1)
  exact (a.add (const 14)).add ((rows.mul rows).mul (const 3))

theorem budget_poly (F : Classes ℓ) (P : ℕ) : Poly (fun n _ => budget F n P) := by
  have hc := (const 87).mul (rows.pow P)
  have hd := ((const 1000).mul (rows.pow P)).add ((const 2).mul (rows.pow 2))
  exact (((stage_poly ℓ (NetFit.scale F.δ F.R)).add hc).add hd).add normalize_poly

end
end GraphClustering.UniformRaw
