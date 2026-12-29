module

public import UniformDesignLists
public import UniformDesignRaw
public import UniformFive

/-! A single-network search run with scalar constants. It has no parameter
for the population class or a membership test. The first accepted slot and
the reported covariance are both retained in the result. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.UniformDesign.Five

open Degree Inference TrialSearch GraphSample UniformLayout
open UniformTrial (prepare safeLoad safeTests tests clipExpr cov flag)
open UniformTrialRow (triple)
variable {ℓ n p L R k : ℕ} {B₂ : ℝ}

section
variable (w : Constants) (c : UniformTrialRow.Program ℓ n p L R)
    (B K Λ c₂ : ℝ) (t : Params) (ξ : Param ℓ)
    (g : Graph n) (b : BitPosterior.Words n) (z : Path.Color.Bits n L R n)
    (Y : Angular.Data n p) (u : TrialRandom ℓ n p)

def trial (j : Slot ℓ n) : Bool :=
  let e := triple (load w B ξ ∘ prepare j.2)
  let a := (execute g b e w c.raw z).value
  (c.decision j.1).run K Λ c₂ t a.scale a.normalized (u.2 j) Y u.1

def domain (j : Slot ℓ n) : Prop :=
  let v := load w B ξ ∘ prepare j.2
  let a := execute g b (triple v) w c.raw z
  (∀ i, safeLoad ξ (prepare j.2 i)) ∧ safeTests v (tests ℓ) ∧ (clipExpr (cov ℓ)).safe v ∧
    a.safe ∧ a.work + a.writes ≤ 2*c.raw.work ∧
    (c.decision j.1).Safe K Λ c₂ t a.value.scale a.value.normalized (u.2 j) Y u.1

theorem trial_eq (F : Classes ℓ) :
    trial (constants F) c B K Λ c₂ t ξ g b z Y u =
      c.run F B K Λ c₂ t ξ g b z Y u := by
  funext j
  simp only [trial,load_eq,execute_eq]
  rfl

theorem domain_iff (F : Classes ℓ) (j : Slot ℓ n) :
    domain (constants F) c B K Λ c₂ t ξ g b z Y u j ↔
      c.Safe F B K Λ c₂ t ξ g b z Y u j := by
  simp only [domain,load_eq,execute_eq]
  rfl

end

variable [NeZero ℓ]

def answer (w : Constants) (B : ℝ) (ξ : Param ℓ) (bits : Slot ℓ n → Bool) :=
  let x := fun j : Slot ℓ n => load w B ξ ∘ prepare j.2
  let j := (Uniform.trials ℓ n).find? fun i => flag (x i) && bits i
  (j,j.elim 0 fun i => (clipExpr (cov ℓ)).eval (x i))

omit [NeZero ℓ] in
theorem answer_eq (F : Classes ℓ) (B : ℝ) (ξ : Param ℓ) (bits : Slot ℓ n → Bool) :
    answer (constants F) B ξ bits = UniformTrial.answer F B ξ bits := rfl

section
variable (w : Constants) (c : UniformFive.Program ℓ n p L R)
    (B K Λ c₂ : ℝ) (t : Params) (Y : TrialSearch.Raw n p)
    (z : UniformFive.Random ℓ n p L R) (k : ℕ)

def evaluate : Result (Option (Slot ℓ n) × ℝ) :=
  let ξ := fit w c.fit (Y.1 0)
  let bits := trial w c.row B K Λ c₂ t ξ (Y.1 0) (z.1 0) z.2.1 (Y.2 0) z.2.2
  ⟨answer w B ξ bits, fitSafe w c.fit (Y.1 0) ∧
    ∀ j, domain w c.row B K Λ c₂ t ξ (Y.1 0) (z.1 0) z.2.1 (Y.2 0) z.2.2 j,
    c.work c₂ t k⟩

theorem evaluate_eq (F : Classes ℓ) :
    evaluate (constants F) c B K Λ c₂ t Y z k =
      ⟨c.answer F B K Λ c₂ t Y z,c.Safe F B K Λ c₂ t Y z,c.work c₂ t k⟩ := by
  simp only [evaluate,fit_eq,trial_eq,domain_iff,fitSafe_iff,answer_eq]
  rfl

end

def code (w : Constants) (p : ℕ) (h : Ready n k B₂) :
    UniformFive.Program ℓ n p (Path.Basis.walkCutoff n B₂) (n^k) :=
  h.stop ▸ UniformFive.generate ℓ n p (UniformColors.Cutoff.run n B₂) (n^k) w.positive

theorem code_eq (F : Classes ℓ) (p : ℕ) (h : Ready n k B₂) :
    code (ℓ := ℓ) (constants F) p h = UniformFive.code F p h := rfl

end GraphClustering.UniformDesign.Five
end
