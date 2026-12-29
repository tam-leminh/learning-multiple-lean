module

public import UniformTrialTest
public import UniformTrialCandidate

/-! Compute trial inputs from fitted weights and rates. The three design
registers carry the interaction bounds and the subcritical threshold. -/

@[expose] public section
namespace GraphClustering.UniformTrial

open Degree CandidateNet Inference NetEval UniformTrialCandidate
variable {ℓ n : ℕ} {δ R B : ℝ} {ξ : Param ℓ}

abbrev Action (ℓ : ℕ) := Expr (UniformTrialCandidate.Source ℓ) ⊕ Fin 3

def prepare (i : Index ℓ n) : Input ℓ → Action ℓ
  | .weight j => .inl (expr i (.weight j))
  | .rate j => .inl (expr i (.rate j))
  | .rawQ j => .inl (digit n (i.1 j).val)
  | .rawR j => .inl (digit n (i.2.1 j).val)
  | .q j => .inl (expr i (.q j))
  | .r j => .inl (expr i (.r j))
  | .t => .inl (expr i .interaction)
  | .weak => .inr 0
  | .strong => .inr 1
  | .bound => .inr 2

noncomputable def load (F : Classes ℓ) (B : ℝ) (ξ : Param ℓ) : Action ℓ → ℝ :=
  Sum.elim (fun a => a.eval (UniformTrialCandidate.input ξ)) ![F.weak,F.strong,B]

def safeLoad (ξ : Param ℓ) : Action ℓ → Prop :=
  Sum.elim (fun a => a.safe (UniformTrialCandidate.input ξ)) (fun _ => True)

def charge : Action ℓ → ℕ := Sum.elim Expr.ops (fun _ => 1)

theorem prepared (F : Classes ℓ) (B : ℝ) (hδ : 0 < δ) (hξ : InBox δ R ξ) (i : Index ℓ n) :
    load F B ξ ∘ prepare i =
      read ξ (TrialSearch.raw i) (TrialSearch.candidate ξ i) F.weak F.strong B := by
  funext a
  cases a <;> simp only [Function.comp_apply,prepare,load,Sum.elim_inl,Sum.elim_inr,
    expr_eval hδ hξ,digit_eval] <;> rfl

theorem prepared_safe (hδ : 0 < δ) (hξ : InBox δ R ξ) (hn : 0 < n)
    (i : Index ℓ n) (a : Input ℓ) : safeLoad ξ (prepare i a) := by
  cases a <;> first | exact expr_safe hδ hξ hn i _ | exact digit_safe _ hn _ | trivial

theorem prepare_cost (i : Index ℓ n) (a : Input ℓ) :
    charge (prepare i a) ≤ (18*ℓ+23)*(n+1) := by
  apply le_trans _ (cost_le ℓ n)
  have h (k : Fin (2*n+1)) : (digit n k.val : Expr (UniformTrialCandidate.Source ℓ)).ops ≤
      UniformTrialCandidate.cost ℓ n := (digit_ops (Nat.le_of_lt_succ k.isLt)).trans (by unfold UniformTrialCandidate.cost; omega)
  cases a with
  | weight j => exact expr_ops i (.weight j)
  | rate j => exact expr_ops i (.rate j)
  | rawQ j => exact h (i.1 j)
  | rawR j => exact h (i.2.1 j)
  | q j => exact expr_ops i (.q j)
  | r j => exact expr_ops i (.r j)
  | t => exact expr_ops i .interaction
  | weak | strong | bound => change 1 ≤ UniformTrialCandidate.cost ℓ n; unfold UniformTrialCandidate.cost; omega

def work (i : Index ℓ n) := (∑ a, charge (prepare i a)) + testWork ℓ

theorem polynomial (i : Index ℓ n) :
    work i ≤ (Fintype.card (Input ℓ) * (18*ℓ+23) + testWork ℓ) * (n+1) := by
  rw [work,Nat.add_mul,Nat.mul_assoc]
  refine Nat.add_le_add ?_ (Nat.le_mul_of_pos_right _ (by omega))
  simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => prepare_cost i a

theorem trial [NeZero ℓ] (F : Classes ℓ) (B : ℝ) (hδ : 0 < δ) (hξ : InBox δ R ξ)
    (hn : 0 < n) (i : Index ℓ n) :
    let x := load F B ξ ∘ prepare i
    (∀ a, safeLoad ξ (prepare i a)) ∧ safeTests x (tests ℓ) ∧ (clipExpr (cov ℓ)).safe x ∧
    (passes x (tests ℓ) ↔ TrialSearch.keep F B ξ i) ∧
    (clipExpr (cov ℓ)).eval x =
      ShortSearch.clip (Degree.covariance ξ (TrialSearch.candidate ξ i)) := by
  dsimp only
  rw [prepared F B hδ hξ]
  exact ⟨prepared_safe hδ hξ hn i,(safe hδ hξ).1,(safe hδ hξ).2,keep_iff F i,report_eq⟩

end GraphClustering.UniformTrial
