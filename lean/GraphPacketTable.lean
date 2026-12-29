module

public import GraphPacketScore
public import GraphSweepScan

/-! One compiled evaluator per search level. All inputs at that level use the same arithmetic gates and the same normalization checks. -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace GraphClustering.GraphPacket

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle Cycle.Compute
open GraphSample GraphSample.BitPosterior

variable {ℓ m n p K P : ℕ} [NeZero ℓ] {F : Classes ℓ} {B : ℝ} {Ω : Type}
variable {B₁ : ℝ} {S : Setup F B₁} {g : Given}

/-- The order of every cycle used by search is eventually at most n. -/
theorem horizon_bound : ∀ᶠ n : ℕ in atTop, 4^searchHorizon n ≤ n := by
  have h := (testM_decay 0).const_mul (4:ℝ)
  simp only [pow_zero,mul_one,mul_zero] at h
  filter_upwards [eventually_ge_atTop 1,h.eventually (ge_mem_nhds zero_lt_one)] with n hn hu
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq := zero_lt_one.trans_le hp
  rw [show (-1/3:ℝ) = -(1/3) by norm_num,Real.rpow_neg hq.le,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),one_mul] at hu
  have hl : (n:ℝ)^(1/3:ℝ) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have he : 4 * testM n ≤ n := by exact_mod_cast hu.trans hl
  exact (Nat.pow_le_pow_right (by decide) (searchHorizon_le n)).trans
    ((show 4^(testJ n+1) = 4 * testM n from pow_succ' _ _).le.trans he)

omit [NeZero ℓ] in
theorem cost_mono (F : Classes ℓ) (m n p P : ℕ) {u v : ℕ} (h : u ≤ v) :
    cost F m n p P u ≤ cost F m n p P v := by
  unfold cost scoreCost studyCost
  gcongr

abbrev Table (ℓ m n p K : ℕ) (B : ℝ) :=
  Fin (searchHorizon n) → Guarded (Wire ℓ m n p K B) m

structure Correct (F : Classes ℓ) (c : Table ℓ m n p K B) (P : ℕ) : Prop where
  size : ∀ i, (c i).cost ≤ cost F m n p P n
  safe : ∀ i (u : Input ℓ m n p K B), (c i).safe (u.source F)
  exact : ∀ i (u : Input ℓ m n p K B),
    (c i).eval (u.source F) = if u.good F then some (u.value F (i.val+1)) else none

theorem table_exists (F : Classes ℓ) (m p : ℕ) (hn : 0 < n) (hj : 4^searchHorizon n ≤ n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) K P) :
    ∃ c : Table ℓ m n p K B, Correct F c P := by
  choose c hc using fun i : Fin (searchHorizon n) => packet F m p hn hp (i.val+1)
  exact ⟨c,fun i => (hc i).1.trans (cost_mono _ _ _ _ _ ((Nat.pow_le_pow_right
    (by decide) i.isLt).trans hj)),fun i u => ((hc i).2 u).1,fun i u => ((hc i).2 u).2⟩

def call (c : Table ℓ m n p K B) (Y : GraphSample.Data m n p)
    (b : BitPosterior.Bits m n) (z : Seeds m n K B) (f : Fin m → Param ℓ)
    (j : ℕ) (e : Triple ℓ) : Option ℝ :=
  if hj : j-1 < searchHorizon n then
    (c ⟨j-1,hj⟩).eval ((Input.mk Y b z e).wires f)
  else none

/-- The extra operations cover index arithmetic, the bounds test, branching,
and the lookup of the level-specific code. -/
def pay (c : Table ℓ m n p K B) (j : ℕ) (_e : Triple ℓ) : ℕ :=
  if hj : j-1 < searchHorizon n then (c ⟨j-1,hj⟩).cost + 8 else 8

theorem Correct.evaluates [NeZero m] {c : Table ℓ m n p K B} (hc : Correct F c P)
    (S : Setup F B₁) (g : Given) (a : CandidateNet.Info)
    (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n) (z : Seeds m n K B)
    {f : Fin m → Param ℓ} (hf : ∀ r, f r = CandidateNet.fit F (Y.1 r)) :
    GraphSweep.Evaluates S B g a (fun i => Path.Color.bitDraws (z i))
      (BitPosterior.complete F (Y,b)) (call c Y b z f) (pay c) (cost F m n p P n + 8) := by
  intro j hj e _
  obtain ⟨hl,hr⟩ := mem_Icc.mp hj
  have hj' : j-1 < searchHorizon n := by omega
  let u : Input ℓ m n p K B := ⟨Y,b,z,e⟩
  let i : Fin (searchHorizon n) := ⟨j-1,hj'⟩
  rw [call,dite_eq_left hj',pay,dite_eq_left hj']
  refine ⟨?_,Nat.add_le_add_right (hc.size i) _⟩
  rw [show f = (fun r => CandidateNet.fit F (Y.1 r)) from funext hf]
  have he := hc.exact i u
  rw [show i.val + 1 = j by change j-1+1 = j; omega] at he
  exact he

end GraphClustering.GraphPacket
end
