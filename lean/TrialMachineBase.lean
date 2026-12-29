module

public import TrialCostScan
public import TrialCostCompile

/-! A full arithmetic program for the realized trial search, from the observed inputs and the random arrays. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialMachine

open Filter Degree Inference GraphSample TrialSearch CandidateNet TrialCost
variable {ℓ n p k P : ℕ} [NeZero ℓ] {B : ℝ} {F : Classes ℓ}


structure Program (ℓ n p k : ℕ) (B : ℝ) where
  degree : Fin n → NetEval.Expr (Edge n)
  pre : Pre ℓ n
  body : Circuit (Wire ℓ n p k B)

def Program.degrees (c : Program ℓ n p k B) (x : Graph n) (v : Fin n) :=
  (c.degree v).eval (graphInput x)

def Program.eval (c : Program ℓ n p k B) (F : Classes ℓ)
    (Y : TrialSearch.Raw n p) (z : TrialSearch.Seed ℓ n p k B) : ℝ :=
  let ξ := c.pre.output F (c.degrees (Y.1 0))
  c.body.eval (wires ξ (Y,z))

/-- Every gate in the body guards partial operations itself. The prefix is
safe on every Boolean input, including graphs outside the model support. -/
def Program.Safe (c : Program ℓ n p k B) (F : Classes ℓ) : Prop :=
  ∀ g : Graph n, (∀ i, (c.degree i).safe (graphInput g)) ∧ c.pre.Safe F (c.degrees g)

def randomCost (ℓ n p k : ℕ) (B : ℝ) :=
  BitPosterior.bitCount 1 n + Path.Color.bitCount n (Path.Basis.walkCutoff n B) (n^k) n +
  (n*p + Fintype.card (Slot ℓ n)*p)

def Program.cost (c : Program ℓ n p k B) : ℕ :=
  randomCost ℓ n p k B + ((∑ i, (c.degree i).ops) + c.pre.ops) + c.body.cost

def budget (F : Classes ℓ) (n p P : ℕ) :=
  (1*n^4 + 29*n^P + (n*p + slotCount ℓ n*p)) +
    (n*(n*n*2+1) + preCost F * (n+1)^bound ℓ) + (8*searchCost F n p P+1)

theorem random_bound (ℓ p : ℕ) (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) k P) :
    randomCost ℓ n p k B ≤ 1*n^4 + 29*n^P + (n*p + slotCount ℓ n*p) := by
  rw [randomCost,slot_count]
  exact Nat.add_le_add_right (Nat.add_le_add (BitPosterior.bitCount_le 1 n)
    ((Nat.le_add_right _ _).trans hp.cost)) _

theorem build (F : Classes ℓ) (B₁ K Λ r : ℝ) (t : Params) (hn : 0 < n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) k P)
    (ht : steps t n r ≤ n) (p : ℕ) :
    ∃ c : Program ℓ n p k B, c.Safe F ∧ c.cost ≤ budget F n p P ∧
      ∀ Y z, c.eval F Y z = estimator F B₁ B K Λ r t Y z := by
  obtain ⟨body,hcost,he⟩ := compile (x := TrialCost.source F)
    (estimate (p := p) F B₁ K Λ r t hn hp ht)
  obtain ⟨a,ha,hfit⟩ := preprocess F hn
  choose d hd using fun i : Fin n => degree_runs i
  let c : Program ℓ n p k B := ⟨d,a,body⟩
  have hdeg (g : Graph n) : c.degrees g = degreeInput g := funext fun i => (hd i).2.2.1 g
  refine ⟨c,?_,?_,?_⟩
  · intro g
    rw [hdeg]
    exact ⟨fun i => (hd i).2.2.2 g,(hfit g).1⟩
  · have hsize : ∑ i, (d i).ops ≤ n*(n*n*2+1) := by
      simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
        sum_le_sum (s := univ) (fun i _ => (hd i).2.1)
    exact Nat.add_le_add (Nat.add_le_add (random_bound ℓ p hp) (Nat.add_le_add hsize ha)) hcost
  · intro Y z
    rw [Program.eval,hdeg]
    change body.eval (wires (a.output F (degreeInput (Y.1 0))) (Y,z)) = _
    rw [(hfit _).2]
    exact he (Y,z)

end GraphClustering.TrialMachine
end
