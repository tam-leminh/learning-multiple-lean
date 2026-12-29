module

public import UniformPacket
public import UniformRawCache

/-! Composition of the generated path, score and search programs.
One seed is supplied per replicate and shared across all candidates. -/

@[expose] public section
namespace GraphClustering.UniformPacketRaw
open Degree Inference CandidateNet Cube GraphClustering.Cycle GraphSample

variable {ℓ m n p L R K : ℕ} {F : Classes ℓ} {B₁ B₂ : ℝ}

/-- The first stage produces scales and path matrices. The second stage
runs the level code on their stored entries and the observed features. -/
structure Program (ℓ m n p L R : ℕ) where
  raw : UniformRaw.Program ℓ n L R
  code : ℕ → UniformPacket.Program m n p

def generate (ℓ m n p L R : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) : Program ℓ m n p L R :=
  ⟨UniformRaw.generate ℓ n L R hd,UniformPacket.generate m n p⟩

abbrev Colors (m n L R : ℕ) := Fin m → Path.Color.Bits n L R n

def seedSize (m n L R : ℕ) := m * UniformRaw.seedSize n L R

theorem seed_eq (m n L R : ℕ) :
    seedSize m n L R = BitPosterior.bitCount m n + m * Path.Color.bitCount n L R n := by
  rw [seedSize,UniformRaw.seed_eq,BitPosterior.bitCount,BitPosterior.bitCount]
  ring

noncomputable section

namespace Program
variable (c : Program ℓ m n p L R)

-- Drawing and storing the complete seed is charged even for an empty list.
-- The call cost covers reading the seed at each candidate and writing
-- the cached intermediate entries before their reuse in the score.
def work (xs : List (List (Work.Packet ℓ))) :=
  seedSize m n L R + UniformPacket.work c.code (2*c.raw.work) xs

variable (F : Classes ℓ) (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n)
    (z : Colors m n L R)

def paths (e : Triple ℓ) : UniformPacket.Matrices m n :=
  let results := Vector.ofFn fun r : Fin m =>
    (UniformRaw.Cache.execute c.raw F (Y.1 r) (b r) (z r) e).value.pair
  fun r => results[r]

def run (xs : List (List (Work.Packet ℓ))) : ℝ :=
  (UniformPacket.scan c.code (c.paths F Y b z) Y 1 xs).2

def Safe :=
  (∀ e r, let x := UniformRaw.Cache.execute c.raw F (Y.1 r) (b r) (z r) e
          x.safe ∧ x.work = c.raw.work ∧ x.work + x.writes ≤ 2*c.raw.work) ∧
  UniformPacket.Safe c.code (c.paths F Y b z) Y

end Program

def budget (F : Classes ℓ) (m n p P : ℕ) :=
  m * UniformRaw.budget F n P + UniformPacket.budget F m n p (2*UniformRaw.budget F n P)

theorem budget_poly (F : Classes ℓ) (m P : ℕ) :
    GraphSweepCost.Poly (fun n p => budget F m n p P) := by
  have h := UniformRaw.budget_poly F P
  exact ((GraphSweepCost.const m).mul h).add (UniformPacket.budget_poly F m ((GraphSweepCost.const 2).mul h))

variable [NeZero ℓ] [NeZero m]

theorem correct (S : Setup F B₁) (g : Given) (a : CandidateNet.Info)
    (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n) (z : GraphPacket.Seeds m n K B₂)
    (hj : 4^searchHorizon n ≤ n) {t : ℕ}
    (hlen : Path.Basis.walkCutoff n B₂ + 1 ≤ n)
    (ht : 2^(Path.Basis.walkCutoff n B₂ + 1) ≤ n^t) :
    let c := generate ℓ m n p (Path.Basis.walkCutoff n B₂) (n^K) (NetFit.scale_pos F.δ F.R)
    let xs := GraphSweep.rows S g a (Y.1 0)
    c.Safe F Y b z ∧ c.run F Y b z xs =
      GraphSweep.estimate S B₂ g a (fun i => Path.Color.bitDraws (z i))
        (BitPosterior.complete F (Y,b)) ∧ c.work xs ≤ budget F m n p (K+t+8) := by
  intro c xs
  have hn : 0 < n := by omega
  have hp (e : Triple ℓ) (r : Fin m) :=
    UniformRaw.packet F hn (GraphPacket.Input.mk Y b z e) r
  have hw : c.raw.work ≤ UniformRaw.budget F n (K+t+8) :=
    UniformRaw.work_direct F K hlen ht
  obtain ⟨hs,he,hl⟩ := UniformPacket.correct S g a Y b z (c.paths F Y b z) (2*c.raw.work)
    (fun e r => by simpa [Program.paths,UniformRaw.Cache.execute_value,c,generate] using (hp e r).2) hn hj
  refine ⟨⟨?_,hs⟩,he,?_⟩
  · intro e r x
    exact ⟨UniformRaw.Cache.execute_safe _ _ _ _ _ _ (hp e r).1,
      UniformRaw.Cache.execute_work ..,UniformRaw.Cache.execute_bound ..⟩
  unfold Program.work budget
  refine Nat.add_le_add (Nat.mul_le_mul_left m ((UniformRaw.seed_le c.raw).trans hw))
    (hl.trans ?_)
  unfold UniformPacket.budget
  gcongr

end
end GraphClustering.UniformPacketRaw
