module

public import GraphPacketTable
public import GraphSweepScan

/-! Compose the candidate and packet machines on graph and feature data with two finite families of bits. -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace GraphClustering.GraphSweepCost

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle Cycle.Compute
open GraphSample GraphSample.BitPosterior

variable {ℓ m n p K P : ℕ} [NeZero ℓ] {F : Classes ℓ} {B : ℝ} {Ω : Type}
open GraphPacket

variable [NeZero m] {B₁ : ℝ} {S : Setup F B₁} {g : Given}

structure Program (ℓ m n p K : ℕ) (B : ℝ) where
  degree : Fin n → NetEval.Expr (Edge n)
  pre : Pre ℓ n
  sweep : Work.Machine ℓ
  table : Table ℓ m n p K B

def Program.degrees (c : Program ℓ m n p K B) (x : Graph n) (v : Fin n) :=
  (c.degree v).eval (graphInput x)

def Program.fits (c : Program ℓ m n p K B) (F : Classes ℓ) (Y : GraphSample.Data m n p) :=
  fun i => c.pre.output F (c.degrees (Y.1 i))

def Program.source (c : Program ℓ m n p K B) (S : Setup F B₁)
    (a : CandidateNet.Info) (Y : GraphSample.Data m n p) :=
  S.input c.pre (c.degrees (Y.1 0)) a

def Program.run (c : Program ℓ m n p K B) (S : Setup F B₁)
    (a : CandidateNet.Info) (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n)
    (z : Seeds m n K B) : ℝ :=
  let f := c.fits F Y
  let xs := c.sweep.sweep (searchHorizon n) (c.source S a Y)
  (GraphSweep.scan m (call c.table Y b z f) 1 xs).2

/-- Every division and square root is safe on the branch where it executes.
The packet guarantee includes arbitrary input triples, even if absent from all lists. -/
def Program.Safe (c : Program ℓ m n p K B) (S : Setup F B₁)
    (a : CandidateNet.Info) (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n)
    (z : Seeds m n K B) : Prop :=
  (∀ r v, (c.degree v).safe (graphInput (Y.1 r))) ∧
  (∀ r, c.pre.Safe F (c.degrees (Y.1 r))) ∧
  c.sweep.sweepSafe (searchHorizon n) (c.source S a Y) ∧
  (∀ i e, (c.table i).safe ((Input.mk Y b z e).wires (c.fits F Y)))

/-- Charge the two bit arrays once, one degree fit on every graph, and a
second fit of graph zero for the sweep. The packet calculation may recompute
posterior tables and path entries. The scan charges every call. -/
def Program.work (c : Program ℓ m n p K B) (S : Setup F B₁)
    (a : CandidateNet.Info) (Y : GraphSample.Data m n p) : ℕ :=
  let x := c.source S a Y
  let k := searchHorizon n
  BitPosterior.bitCount m n + m * Path.Color.bitCount n (Path.Basis.walkCutoff n B) (n^K) n +
    m * ((∑ i, (c.degree i).ops) + c.pre.ops) +
    (c.pre.ops + c.sweep.sweepWork k x) +
    GraphSweep.scanWork (pay c.table) 1 (c.sweep.sweep k x)

def prefixCost (F : Classes ℓ) (n : ℕ) := totalCost F * (n+1)^bound ℓ

def budget (F : Classes ℓ) (m n p P : ℕ) :=
  m*n^4 + m*(29*n^P) +
    m * (n*(n*n*2+1) + prefixCost F n) +
    prefixCost F n +
    (8 + prefixCost F n * ((cost F m n p P n + 8) + 24))

theorem build (S : Setup F B₁) (g : Given) (hn : 0 < n)
    (hs : S.computable n) (hj : 4^searchHorizon n ≤ n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) K P) (m p : ℕ) [NeZero m] :
    ∃ c : Program ℓ m n p K B, ∀ (a : CandidateNet.Info) (Y : GraphSample.Data m n p)
      (b : BitPosterior.Bits m n) (z : Seeds m n K B),
      c.Safe S a Y b z ∧
      c.run S a Y b z = GraphSweep.estimate S B g a (fun i => Path.Color.bitDraws (z i))
        (BitPosterior.complete F (Y,b)) ∧
      c.work S a Y ≤ budget F m n p P := by
  obtain ⟨u,t,h⟩ := GraphSweep.rows_program hs g
  obtain ⟨d,hd⟩ := table_exists F m p hn hj hp
  choose f hf using fun i : Fin n => degree_runs i
  let c : Program ℓ m n p K B := ⟨f,u,t,d⟩
  have hdeg (x : Graph n) : c.degrees x = degreeInput x := funext fun i => (hf i).2.2.1 x
  refine ⟨c,?_⟩
  intro a Y b z
  have hfit (i : Fin m) : c.fits F Y i = CandidateNet.fit F (Y.1 i) := by
    rw [Program.fits,hdeg]
    exact (h (Y.1 i) a).2.1
  have h0 : c.source S a Y = S.input u (degreeInput (Y.1 0)) a := by
    rw [Program.source,hdeg]
  obtain ⟨_,_,hss,hcost,hr⟩ := h (Y.1 0) a
  have he := hd.evaluates S g a Y b z hfit
  obtain ⟨heq,hb⟩ := he.run hs
  have hr' : GraphSweep.rows S g a (Y.1 0) = c.sweep.sweep (searchHorizon n) (c.source S a Y) :=
    h0.symm ▸ hr
  refine ⟨⟨fun i v => (hf v).2.2.2 (Y.1 i),?_,?_,?_⟩,?_,?_⟩
  · intro i
    rw [hdeg]
    exact (h (Y.1 i) a).1
  · rw [h0]
    exact hss
  · intro i e
    rw [show c.fits F Y = _ from funext hfit]
    exact hd.safe i (Input.mk Y b z e)
  · unfold Program.run
    rw [← hr']
    exact heq
  have hpre : c.pre.ops + c.sweep.sweepWork (searchHorizon n) (c.source S a Y) ≤
      prefixCost F n := by
    rw [h0]
    exact hcost
  have hfirst : c.pre.ops ≤ prefixCost F n := (Nat.le_add_right _ _).trans hpre
  have hsize : ∑ i, (c.degree i).ops ≤ n*(n*n*2+1) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => (hf i).2.1)
  have hcolor : Path.Color.bitCount n (Path.Basis.walkCutoff n B) (n^K) n ≤ 29*n^P :=
    (Nat.le_add_right _ _).trans hp.cost
  unfold Program.work budget
  dsimp only
  rw [← hr']
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (BitPosterior.bitCount_le m n) (Nat.mul_le_mul_left _ hcolor))
    (Nat.mul_le_mul_left _ (Nat.add_le_add hsize hfirst))) hpre) hb

end GraphClustering.GraphSweepCost
end
