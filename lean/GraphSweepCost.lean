module

public import GraphSweepCostMachine

/-! Joint polynomial bound in the graph size and feature dimension, including both random bit arrays. -/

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

def Poly (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n p : ℕ, f n p ≤ c * (n+p+1)^d

theorem Poly.add {f g : ℕ → ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun n p => f n p + g n p) := by
  obtain ⟨c,d,hf⟩ := hf
  obtain ⟨e,k,hg⟩ := hg
  refine ⟨c+e,max d k,fun n p => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hf n p).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((hg n p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega) (le_max_right _ _))))

theorem Poly.mul {f g : ℕ → ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun n p => f n p * g n p) := by
  obtain ⟨c,d,hf⟩ := hf
  obtain ⟨e,k,hg⟩ := hg
  refine ⟨c*e,d+k,fun n p => (Nat.mul_le_mul (hf n p) (hg n p)).trans_eq ?_⟩
  rw [pow_add]
  ring

theorem Poly.pow {f : ℕ → ℕ → ℕ} (hf : Poly f) (k : ℕ) :
    Poly (fun n p => f n p ^ k) := by
  obtain ⟨c,d,hf⟩ := hf
  exact ⟨c^k,d*k,fun n p =>
    (Nat.pow_le_pow_left (hf n p) k).trans_eq (by rw [mul_pow,pow_mul])⟩

theorem const (c : ℕ) : Poly (fun _ _ => c) := ⟨c,0,by simp⟩
theorem rows : Poly (fun n _ => n) := ⟨1,1,by simp; omega⟩
theorem cols : Poly (fun _ p => p) := ⟨1,1,by simp; omega⟩

omit [NeZero ℓ] in
theorem raw_poly (F : Classes ℓ) (m P : ℕ) : Poly (fun n _ => rawCost F m n P) := by
  have h : Poly (fun n _ => BitPosterior.work F n) := by
    refine ⟨BitPosterior.coefficient F,BitPosterior.exponent ℓ,fun n p => ?_⟩
    exact (BitPosterior.work_bound F n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))
  exact ((const m).mul h).add (((const (ℓ*2)).add
    (((((const (ℓ*2)).add ((const 29).mul (rows.pow P))).add (const 1)).add
    (const (ℓ*2))).add (const 1))).add (const 1))

omit [NeZero ℓ] in
theorem packet_poly (F : Classes ℓ) (m P : ℕ) : Poly (fun n p => cost F m n p P n) := by
  have h := raw_poly F m P
  have hs : Poly (fun n _ => scaleCost F m n P) :=
    (rows.mul ((rows.mul (((const 2).mul (h.add (const 1))).add (const 1))).add
      (const 1))).add (const 1)
  have hn : Poly (fun n _ => normCost F m n P) :=
    hs.add ((rows.mul rows).mul (h.add (const 1)))
  have hu : Poly (fun n p => studyCost F m n p P n) :=
    (hn.add ((((const 2).mul ((rows.add cols).add rows)).add (const 10)).pow 42)).add
      (rows.mul (const 2))
  have hv : Poly (fun n p => scoreCost F m n p P n) := ((const m).mul hu).add (const m)
  exact (((const 4).mul (((const m).mul hs).add (hv.add (const (m*2))))).add
    (const (8*m))).add (const 8)

omit [NeZero ℓ] in
theorem polynomial (F : Classes ℓ) (m P : ℕ) : Poly (fun n p => budget F m n p P) := by
  have h : Poly (fun n _ => prefixCost F n) :=
    (const (totalCost F)).mul ((rows.add (const 1)).pow (bound ℓ))
  have hb := ((const m).mul (rows.pow 4)).add ((const m).mul ((const 29).mul (rows.pow P)))
  have hp := (const m).mul ((rows.mul (((rows.mul rows).mul (const 2)).add (const 1))).add h)
  have hs := (const 8).add (h.mul (((packet_poly F m P).add (const 8)).add (const 24)))
  exact ((hb.add hp).add h).add hs

/-- For each fixed design there is one program for all observed data, supplied
information, posterior words and color words. The polynomial is independent
of n, p, and the realized inputs. -/
theorem program (S : Setup F B₁) (B : ℝ) (g : Given) (m K P : ℕ) [NeZero m] :
    ∃ A d : ℕ, ∀ᶠ n : ℕ in atTop,
      Path.Color.BitProgram n (Path.Basis.walkCutoff n B) K P →
      ∀ p : ℕ, ∃ c : Program ℓ m n p K B,
        ∀ (a : CandidateNet.Info) (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n)
          (z : Seeds m n K B), c.Safe S a Y b z ∧
          c.run S a Y b z = GraphSweep.estimate S B g a (fun i => Path.Color.bitDraws (z i))
            (BitPosterior.complete F (Y,b)) ∧
          c.work S a Y ≤ A * (n+p+1)^d := by
  obtain ⟨A,d,h⟩ := polynomial F m P
  refine ⟨A,d,?_⟩
  filter_upwards [eventually_gt_atTop 0,S.program,horizon_bound] with n hn hs hj
  intro hp p
  obtain ⟨c,hc⟩ := build S g hn hs hj hp m p
  exact ⟨c,fun a Y b z => ⟨(hc a Y b z).1,(hc a Y b z).2.1,
    (hc a Y b z).2.2.trans (h n p)⟩⟩

/-- Complete operation bound for arbitrary fixed color exponent K and the
specified minimal walk cutoff. No side condition on the sampled graph,
normalization values or observed feature array is needed. -/
theorem full (S : Setup F B₁) (hB : 0 < B) (hB' : B < 1)
    (g : Given) (m K : ℕ) [NeZero m] :
    ∃ A d : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ p : ℕ, ∃ c : Program ℓ m n p K B,
        ∀ (a : CandidateNet.Info) (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n)
          (z : Seeds m n K B), c.Safe S a Y b z ∧
          c.run S a Y b z = GraphSweep.estimate S B g a (fun i => Path.Color.bitDraws (z i))
            (BitPosterior.complete F (Y,b)) ∧
          c.work S a Y ≤ A * (n+p+1)^d := by
  obtain ⟨P,hp⟩ := Path.Color.bitProgram_bounds hB hB' K 1
  obtain ⟨A,d,h⟩ := program S B g m K P
  refine ⟨A,d,?_⟩
  filter_upwards [hp,h] with n hn hc
  have hsize := (hn _ (Path.Basis.walkCutoff_spec n hB hB').2.2).1
  exact hc ⟨hsize,fun hW hz ht => Path.Color.fitsAll_bit_approximate hW hz ht⟩

end GraphClustering.GraphSweepCost
end
