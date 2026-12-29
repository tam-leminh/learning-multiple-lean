module

public import UniformTrialScan
public import UniformDecision
public import UniformRawCache

/-! One level and candidate in the ordered single-network search.
The pass builds the tested triple from the fitted parameter registers.
The stored path matrix supplies both the trace and the probe. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformTrialRow

open Degree Inference TrialSearch GraphSample
open UniformTrial (Input load prepare safeLoad safeTests tests clipExpr cov)
variable {ℓ n p L R : ℕ}

structure Program (ℓ n p L R : ℕ) where
  raw : UniformRaw.Program ℓ n L R
  decision : Fin (n+1) → UniformDecision.Program n p

def generate (ℓ n p L R : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) : Program ℓ n p L R :=
  ⟨UniformRaw.generate ℓ n L R hd, UniformDecision.generate p⟩

noncomputable section

def triple (v : Input ℓ → ℝ) : Triple ℓ :=
  (fun i => v (.q i),fun i => v (.r i),v .t)

namespace Program
variable (c : Program ℓ n p L R) (F : Classes ℓ) (B₁ K Λ c₂ : ℝ) (t : Params)
    (ξ : Param ℓ) (g : Graph n) (b : BitPosterior.Words n) (z : Path.Color.Bits n L R n)
    (Y : Angular.Data n p) (w : TrialRandom ℓ n p) (j : Slot ℓ n)

def paths := UniformRaw.Cache.execute c.raw F g b z (triple (load F B₁ ξ ∘ prepare j.2))

def run :=
  let a := (c.paths F B₁ ξ g b z j).value
  (c.decision j.1).run K Λ c₂ t a.scale a.normalized (w.2 j) Y w.1

def Safe :=
  let v := load F B₁ ξ ∘ prepare j.2
  let a := c.paths F B₁ ξ g b z j
  (∀ i, safeLoad ξ (prepare j.2 i)) ∧ safeTests v (tests ℓ) ∧ (clipExpr (cov ℓ)).safe v ∧
    a.safe ∧ a.work + a.writes ≤ 2*c.raw.work ∧
    (c.decision j.1).Safe K Λ c₂ t a.value.scale a.value.normalized (w.2 j) Y w.1

/-- The scan separately charges preparing and testing each candidate.
This allowance also covers preparing the winning report again. -/
def work := 2 * UniformTrial.work j.2 + 2*c.raw.work + (c.decision j.1).work t c₂

end Program

def prepareBound (ℓ n : ℕ) :=
  (Fintype.card (Input ℓ) * (18*ℓ+23) + UniformTrial.testWork ℓ) * (n+1)

def budget (F : Classes ℓ) (n p P : ℕ) :=
  2 * prepareBound ℓ n + 2 * UniformRaw.budget F n P + UniformDecision.budget n p

open GraphSweepCost (Poly const rows)

theorem prepare_poly (ℓ : ℕ) : Poly (fun n _ => prepareBound ℓ n) :=
  (const _).mul (rows.add (const 1))

theorem polynomial (F : Classes ℓ) (P : ℕ) :
    Poly (fun n p => budget F n p P) :=
  (((const 2).mul (prepare_poly ℓ)).add ((const 2).mul (UniformRaw.budget_poly F P))).add
    UniformDecision.budget_poly

variable [NeZero ℓ]

theorem work_le (F : Classes ℓ) (p k : ℕ) (t : Params) (c₂ : ℝ) {a : ℕ}
    (hlen : L+1 ≤ n) (ht : 2^(L+1) ≤ n^a) (j : Slot ℓ n) :
    (generate ℓ n p L (n^k) (NetFit.scale_pos F.δ F.R)).work c₂ t j ≤
      budget F n p (k+a+8) :=
  Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (UniformTrial.polynomial j.2))
    (Nat.mul_le_mul_left 2 (UniformRaw.work_direct F k hlen ht)))
    (UniformDecision.work_le p j.1 t c₂)

theorem correct (F : Classes ℓ) (B₁ B₂ K Λ c₂ : ℝ) (t : Params)
    (hn : 0 < n) (hΛ : 1 ≤ Λ) (ht : steps t n (dyadic c₂ n) ≤ n)
    (g : Graph n) (b : BitPosterior.Words n)
    (z : Path.Color.Bits n (Path.Basis.walkCutoff n B₂) R n)
    (Y : Angular.Data n p) (w : TrialRandom ℓ n p) (j : Slot ℓ n) :
    let c := generate ℓ n p (Path.Basis.walkCutoff n B₂) R (NetFit.scale_pos F.δ F.R)
    let ξ := CandidateNet.fit F g
    let A := GraphApprox.rawMatrix F B₂ (Path.Color.bitDraws z) g (BitPosterior.draws F g b)
      (candidate ξ j.2)
    let H := Path.normalized A
    c.Safe F B₁ K Λ c₂ t ξ g b z Y w j ∧
    (c.run F B₁ K Λ c₂ t ξ g b z Y w j = true ↔ 1/2 ≤ Path.Z A ∧ (H^4).trace ≤ K*n ∧
      accepts t (dyadic c₂ n) (Replicate.operator H) (w.2 j) (attenuated (level Λ j.1) Y w.1)) := by
  intro c ξ A H
  have hξ := CandidateNet.fit_box F hn g
  obtain ⟨hp,hg,hc,_⟩ := UniformTrial.trial F B₁ (half_pos F.positive) hξ hn j.2
  have he : triple (load F B₁ ξ ∘ prepare j.2) = candidate ξ j.2 := by
    rw [UniformTrial.prepared F B₁ (half_pos F.positive) hξ]
    rfl
  have hA : A.IsSymm := Path.Approx.raw_symm _ _ _
  obtain ⟨hs,hr⟩ := UniformRaw.correct F hn B₂ g b z (candidate ξ j.2)
  dsimp only [Program.Safe,Program.run,Program.paths]
  rw [he,UniformRaw.Cache.execute_value]
  change c.raw.run F g b z (candidate ξ j.2) = _ at hr
  rw [hr]
  exact ⟨⟨hp,hg,hc,UniformRaw.Cache.execute_safe _ _ _ _ _ _ hs,
    UniformRaw.Cache.execute_bound ..,
    UniformDecision.safe j.1 K Λ c₂ t (Path.Z A) H (w.2 j) Y w.1 hn hΛ⟩,
    UniformDecision.run_eq j.1 K Λ c₂ t (Path.Z A) H (w.2 j) Y w.1
      (Path.normalized_symm hA) ht⟩

end
end GraphClustering.UniformTrialRow
