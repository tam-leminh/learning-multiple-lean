module

public import UniformDesignLists
public import UniformDesignRaw
public import UniformFour

/-! Evaluation of the replicated estimator uses a finite tuning vector.
The population support and its pointwise endpoints do not occur among
the operational inputs. Equality includes the charge on every input. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.UniformDesign.Four

open Degree Inference CandidateNet GraphSample UniformLayout
variable {ℓ m n p L R k : ℕ} {F : Classes ℓ} {B B₂ : ℝ}

section
variable (w : Constants) (c : UniformPacketRaw.Program ℓ m n p L R)
    (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n)
    (z : UniformPacketRaw.Colors m n L R)

def paths (e : Triple ℓ) : UniformPacket.Matrices m n :=
  let results := Vector.ofFn fun r : Fin m =>
    (execute (Y.1 r) (b r) e w c.raw (z r)).value.pair
  fun r => results[r]

def domain : Prop :=
  (∀ e r, let x := execute (Y.1 r) (b r) e w c.raw (z r)
          x.safe ∧ x.work = c.raw.work ∧ x.work + x.writes ≤ 2*c.raw.work) ∧
  UniformPacket.Safe c.code (paths w c Y b z) Y

theorem paths_eq (F : Classes ℓ) :
    paths (constants F) c Y b z = c.paths F Y b z := by
  funext e
  simp only [paths,execute_eq]
  rfl

theorem domain_iff (F : Classes ℓ) :
    domain (constants F) c Y b z ↔ c.Safe F Y b z := by
  simp only [domain,execute_eq,paths_eq]
  rfl

end

section
variable [NeZero m] (w : Constants) (c : UniformFour.Program ℓ m n p L R)
    (a : CandidateNet.Info) (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n)
    (z : UniformPacketRaw.Colors m n L R) (k : ℕ)

def evaluate (t : Lists.Tuning) : Result ℝ :=
  let ξ := fit w c.fit (Y.1 0)
  let xs := Lists.evaluate w c.lists t a ξ
  let out := UniformPacket.scan c.packets.code (paths w c.packets Y b z) Y 1 xs.value
  ⟨out.2, fitSafe w c.fit (Y.1 0) ∧ xs.safe ∧ domain w c.packets Y b z,
    UniformColors.setupWork n k + c.fit.work + xs.work + c.packets.work xs.value⟩

theorem evaluate_eq [NeZero ℓ] (S : Setup F B) :
    evaluate (constants F) c a Y b z k (Lists.tuning S) =
      ⟨c.run S a Y b z,c.Safe S a Y b z,c.work S a Y k⟩ := by
  simp only [evaluate,fit_eq,Lists.evaluate_eq,domain_iff,paths_eq,fitSafe_iff]
  rfl

end

variable [NeZero ℓ]

/-- The proof of readiness only transports the types of the two color arrays. -/
def code (w : Constants) (g : Cube.Given) (m p : ℕ) (h : Ready n k B₂) :
    UniformFour.Program ℓ m n p (Path.Basis.walkCutoff n B₂) (n^k) :=
  h.stop ▸ UniformFour.generate ℓ m n p (UniformColors.Cutoff.run n B₂) (n^k) w.positive g

theorem code_eq (F : Classes ℓ) (g : Cube.Given) (m p : ℕ) (h : Ready n k B₂) :
    code (ℓ := ℓ) (constants F) g m p h = UniformFour.code F g m p h := rfl

end GraphClustering.UniformDesign.Four
end
