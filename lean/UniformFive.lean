module

public import UniformLayout
public import UniformPre
public import UniformTrialRow

/-! Generated single-network search. The repeated calls read the same
posterior and coloring words and the same fresh Gaussian matrix. There
is one Gaussian start vector for every position in the finite scan. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformFive

open Filter Degree Inference TrialSearch GraphSample Path.Basis
open UniformLayout (Ready)
open GraphSweepCost (Poly const rows cols)
variable {ℓ n p L R k : ℕ} {B₂ : ℝ}

structure Program (ℓ n p L R : ℕ) where
  fit : UniformPre.Program ℓ n
  row : UniformTrialRow.Program ℓ n p L R

def generate (ℓ n p L R : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) : Program ℓ n p L R :=
  ⟨UniformPre.generate ℓ n hd, UniformTrialRow.generate ℓ n p L R hd⟩

abbrev Random (ℓ n p L R : ℕ) :=
  BitPosterior.Bits 1 n × Path.Color.Bits n L R n × TrialRandom ℓ n p

def count (ℓ n : ℕ) := (n+1) * CandidateNet.Work.meshSize ℓ n

def draws (ℓ n p L R : ℕ) :=
  UniformRaw.seedSize n L R + (n*p + (Uniform.trials ℓ n).length*p)

theorem draws_eq (ℓ n p L R : ℕ) :
    draws ℓ n p L R = BitPosterior.bitCount 1 n + Path.Color.bitCount n L R n +
      (n*p + Fintype.card (Slot ℓ n)*p) := by
  rw [draws,UniformRaw.seed_eq,Uniform.trials_count]
  simp [CandidateNet.Work.meshSize,Slot,Nat.mul_assoc]

theorem count_poly (ℓ : ℕ) : Poly (fun n _ => count ℓ n) := by
  have h := (((const 2).mul rows).add (const 1)).pow ℓ
  exact (rows.add (const 1)).mul (((h.mul h).mul (const 2)).mul (rows.add (const 1)))

noncomputable section

namespace Program
variable (c : Program ℓ n p L R) (F : Classes ℓ) (B₁ K Λ c₂ : ℝ) (t : Params)
    (Y : TrialSearch.Raw n p) (z : Random ℓ n p L R)

def answer [NeZero ℓ] :=
  let ξ := c.fit.run F (Y.1 0)
  let bits := c.row.run F B₁ K Λ c₂ t ξ (Y.1 0) (z.1 0) z.2.1 (Y.2 0) z.2.2
  UniformTrial.answer F B₁ ξ bits

def run [NeZero ℓ] := (c.answer F B₁ K Λ c₂ t Y z).2

def Safe :=
  c.fit.Safe F (Y.1 0) ∧
    ∀ j, c.row.Safe F B₁ K Λ c₂ t (c.fit.run F (Y.1 0)) (Y.1 0) (z.1 0) z.2.1 (Y.2 0) z.2.2 j

def work (k : ℕ) :=
  UniformColors.setupWork n k + draws ℓ n p L R + c.fit.work + UniformTrial.scanWork ℓ n +
    ((Uniform.trials ℓ n).map (c.row.work c₂ t)).sum

end Program

def budget (F : Classes ℓ) (n p k P : ℕ) :=
  UniformColors.setupWork n k + (UniformRaw.budget F n P + (n*p + count ℓ n * p)) +
    UniformPre.budget F n + (1 + count ℓ n * (UniformTrialRow.prepareBound ℓ n + 3)) +
    count ℓ n * UniformTrialRow.budget F n p P

theorem polynomial (F : Classes ℓ) (k P : ℕ) : Poly (fun n p => budget F n p k P) := by
  have h := count_poly ℓ
  have hd := (UniformRaw.budget_poly F P).add ((rows.mul cols).add (h.mul cols))
  have hs := (const 1).add (h.mul ((UniformTrialRow.prepare_poly ℓ).add (const 3)))
  exact ((((UniformLayout.polynomial k).add hd).add (UniformPre.budget_poly F)).add hs).add
    (h.mul (UniformTrialRow.polynomial F P))

variable [NeZero ℓ]

theorem work_le (F : Classes ℓ) (p k : ℕ) (c₂ : ℝ) (t : Params) {a : ℕ}
    (hlen : L + 1 ≤ n) (ht : 2^(L+1) ≤ n^a) :
    (generate ℓ n p L (n^k) (NetFit.scale_pos F.δ F.R)).work c₂ t k ≤
      budget F n p k (k+a+8) := by
  let c := generate ℓ n p L (n^k) (NetFit.scale_pos F.δ F.R)
  have hs := (UniformRaw.seed_le c.row.raw).trans (UniformRaw.work_direct F k hlen ht)
  have hd : draws ℓ n p L (n^k) ≤
      UniformRaw.budget F n (k+a+8) + (n*p + count ℓ n*p) := by
    rw [draws,Uniform.trials_count]
    exact Nat.add_le_add_right hs _
  have hr (l : List (Slot ℓ n)) : (l.map (c.row.work c₂ t)).sum ≤
      l.length * UniformTrialRow.budget F n p (k+a+8) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*_)]
      exact Nat.add_le_add (UniformTrialRow.work_le F p k t c₂ hlen ht j) ih
  have hr' := hr (Uniform.trials ℓ n)
  rw [Uniform.trials_count] at hr'
  have hn : 0 < n := by omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hd _)
    (UniformPre.correct F hn).1) (UniformTrial.scan_bound ℓ n)) hr'

theorem correct (F : Classes ℓ) (B₁ B₂ K Λ c₂ : ℝ) (t : Params)
    (hn : 0 < n) (hΛ : 1 ≤ Λ) (ht : steps t n (dyadic c₂ n) ≤ n)
    (Y : TrialSearch.Raw n p) (z : TrialSearch.Seed ℓ n p k B₂) :
    let c := generate ℓ n p (walkCutoff n B₂) (n^k) (NetFit.scale_pos F.δ F.R)
    c.Safe F B₁ K Λ c₂ t Y z ∧
    (c.answer F B₁ K Λ c₂ t Y z).1 =
        pick F B₁ B₂ K Λ (dyadic c₂ n) t (TrialSearch.complete F (Y,z)) ∧
      c.run F B₁ K Λ c₂ t Y z = estimator F B₁ B₂ K Λ (dyadic c₂ n) t Y z := by
  intro c
  obtain ⟨hs,he⟩ := (UniformPre.correct F hn).2 (Y.1 0)
  change c.fit.run F (Y.1 0) = _ at he
  have hr := UniformTrialRow.correct F B₁ B₂ K Λ c₂ t hn hΛ ht
    (Y.1 0) (z.1 0) z.2.1 (Y.2 0) z.2.2
  rw [Program.Safe,Program.run,Program.answer,he]
  refine ⟨⟨hs,fun j => (hr j).1⟩,?_,?_⟩
  · exact UniformTrial.first_eq F B₁ B₂ K Λ (dyadic c₂ n) t hn (Y.1 0)
      (BitPosterior.draws F (Y.1 0) (z.1 0)) (Path.Color.bitDraws z.2.1) (Y.2 0) z.2.2 _
      (fun j => (hr j).2)
  exact UniformTrial.scan_eq F B₁ B₂ K Λ (dyadic c₂ n) t hn (Y.1 0)
    (BitPosterior.draws F (Y.1 0) (z.1 0)) (Path.Color.bitDraws z.2.1) (Y.2 0) z.2.2 _
    (fun j => (hr j).2)

/-- Transport only aligns the seed type. The second stage is built from
the actual register value returned by the finite cutoff scan. -/
def code (F : Classes ℓ) (p : ℕ) (h : Ready n k B₂) :
    Program ℓ n p (walkCutoff n B₂) (n^k) :=
  h.stop ▸ generate ℓ n p (UniformColors.Cutoff.run n B₂) (n^k)
    (NetFit.scale_pos F.δ F.R)

theorem code_eq (F : Classes ℓ) (p : ℕ) (h : Ready n k B₂) :
    code F p h =
    generate ℓ n p (walkCutoff n B₂) (n^k) (NetFit.scale_pos F.δ F.R) := by
  have move (x y : ℕ) (e : x = y) :
      (e ▸ generate ℓ n p x (n^k) (NetFit.scale_pos F.δ F.R) :
        Program ℓ n p y (n^k)) =
      generate ℓ n p y (n^k) (NetFit.scale_pos F.δ F.R) := by
    cases e
    rfl
  exact move _ _ h.stop

/-- The coefficient and exponent are chosen before the threshold,
sample size, feature count and observed inputs. -/
theorem full (F : Classes ℓ) (B₁ K Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hB : 0 < B₂) (hB' : B₂ < 1) (t : Params) (k : ℕ) :
    ∃ A d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ h : Ready n k B₂,
      ∀ (p : ℕ) (c₂ : ℝ), steps t n (dyadic c₂ n) ≤ n →
      let c := code F p h
      c.work c₂ t k ≤ A*(n+p+1)^d ∧
      ∀ (Y : TrialSearch.Raw n p) (z : TrialSearch.Seed ℓ n p k B₂),
        c.Safe F B₁ K Λ c₂ t Y z ∧
        (c.answer F B₁ K Λ c₂ t Y z).1 =
        pick F B₁ B₂ K Λ (dyadic c₂ n) t (TrialSearch.complete F (Y,z)) ∧
        c.run F B₁ K Λ c₂ t Y z = estimator F B₁ B₂ K Λ (dyadic c₂ n) t Y z := by
  obtain ⟨a,ha⟩ := UniformLayout.eventually_ready k hB hB'
  obtain ⟨A,d,h⟩ := polynomial F k (k+a+8)
  refine ⟨A,d,?_⟩
  filter_upwards [ha] with n hn
  obtain ⟨hs,hl,hp⟩ := hn
  refine ⟨hs,fun p c₂ ht => ?_⟩
  rw [code_eq]
  exact ⟨(work_le F p k c₂ t hl hp).trans (h n p),
    correct F B₁ B₂ K Λ c₂ t (by omega) hΛ ht⟩

end
end GraphClustering.UniformFive
