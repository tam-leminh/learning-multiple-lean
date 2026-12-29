module

public import UniformTotalAccuracy
public import UniformDesignTheorem5

/-! A single fixed calibration for the one-network theorem. Its
operational inputs are scalars, the observed data and the random seed.
For small dimensions the procedure returns no slot and zero. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
namespace GraphClustering.UniformTotal

open Inference LocalLaw TrialSearch UniformLayout UniformDesign
variable {ℓ n p k N A d : ℕ} {B₂ b Λ u C : ℝ} {F : Classes ℓ}

def five [NeZero ℓ] (v : Constants) (N k : ℕ) (B B₂ K Λ u : ℝ) (t : Params)
    (h : N ≤ n → Ready n k B₂) (Y : TrialSearch.Raw n p) (z : TrialSearch.Seed ℓ n p k B₂) :
    Result (Option (Slot ℓ n) × ℝ) :=
  branch N n (none,0) fun he =>
    Five.evaluate v (Five.code (ℓ := ℓ) v p (h he)) B K Λ u t Y z k

variable [NeZero ℓ]

def single (a : Plan F) (N : ℕ) (Λ u : ℝ) : GraphSample.Rule 1 :=
  rule N (a.rule Λ u) fun _ n p => (default : TrialSearch.Seed ℓ n p a.k a.B₂)

theorem single_eq (a : Plan F) (hn : N ≤ n) (Λ u : ℝ) (i : CandidateNet.Info) (p : ℕ) :
    single a N Λ u i n p = a.rule Λ u i n p := extend_eq _ _ hn

theorem five_correct (a : Plan F) (v : Constants) (h : N ≤ n → Ready n a.k a.B₂)
    (Y : TrialSearch.Raw n p) (z : TrialSearch.Seed ℓ n p a.k a.B₂)
    (hq : ∀ he, let q := Five.code (ℓ := ℓ) v p (h he)
          let r := Five.evaluate v q a.B₁ a.K Λ u a.t Y z a.k
          r.work ≤ A*(n+p+1)^d ∧ r.safe ∧
          r.value = (a.slot Λ u (Y,z),a.output Λ u (Y,z))) :
    let r := five v N a.k a.B₁ a.B₂ a.K Λ u a.t h Y z
    r.safe ∧ r.value.1 = (if N ≤ n then a.slot Λ u (Y,z) else none) ∧
    (∀ i, r.value.2 = (single a N Λ u i n p).output (Y,z)) ∧
    r.work ≤ (2*N+11+A)*(n+p+1)^(d+1) := by
  let q := fun he => Five.evaluate v (Five.code (ℓ := ℓ) v p (h he)) a.B₁ a.K Λ u a.t Y z a.k
  obtain ⟨hs,hv,hw⟩ := bound (A := A) N n p d (none,0) q
    (a.slot Λ u (Y,z),a.output Λ u (Y,z))
    (fun e => ⟨(hq e).2.1,(hq e).2.2,(hq e).1⟩)
  intro r
  refine ⟨hs,?_,?_,hw⟩
  · change (branch N n (none,0) q).value.1 = _
    rw [hv,apply_ite Prod.fst]
  · intro i
    change (branch N n (none,0) q).value.2 = _
    rw [hv,apply_ite Prod.snd]
    rfl

end GraphClustering.UniformTotal
end
