module

public import UniformLayout
public import UniformPre
public import UniformCandidate
public import UniformPacketRaw
public import GraphRandomRule

/-! A single program for the randomized estimator with replicated graphs.
Setup, fitting, list construction, posterior and color bits, all packet
evaluations and the final search are charged to the same polynomial. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformFour

open Filter Degree Inference CandidateNet GraphSample
open Path.Basis GraphClustering.Cycle
open UniformLayout (Ready)
variable {ℓ m n p L R K : ℕ} {F : Classes ℓ} {B₁ B₂ : ℝ}

structure Program (ℓ m n p L R : ℕ) where
  fit : UniformPre.Program ℓ n
  lists : UniformCandidate.Program ℓ n
  packets : UniformPacketRaw.Program ℓ m n p L R

def generate (ℓ m n p L R : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) (g : Cube.Given) :
    Program ℓ m n p L R :=
  ⟨UniformPre.generate ℓ n hd, UniformCandidate.generate ℓ n g,
   UniformPacketRaw.generate ℓ m n p L R hd⟩

noncomputable section

def budget (F : Classes ℓ) (m n p K P : ℕ) :=
  UniformColors.setupWork n K + UniformPre.budget F n + UniformCandidate.budget ℓ n +
    UniformPacketRaw.budget F m n p P

theorem polynomial (F : Classes ℓ) (m K P : ℕ) :
    GraphSweepCost.Poly (fun n p => budget F m n p K P) :=
  (((UniformLayout.polynomial K).add (UniformPre.budget_poly F)).add
    (UniformCandidate.polynomial ℓ)).add (UniformPacketRaw.budget_poly F m P)

variable [NeZero ℓ] [NeZero m]

namespace Program
variable (c : Program ℓ m n p L R) (S : Setup F B₁) (a : CandidateNet.Info)
  (Y : GraphSample.Data m n p) (b : BitPosterior.Bits m n) (z : UniformPacketRaw.Colors m n L R)

def run := c.packets.run F Y b z (c.lists.run S a (c.fit.run F (Y.1 0)))

def Safe :=
  c.fit.Safe F (Y.1 0) ∧ c.lists.Safe S a (c.fit.run F (Y.1 0)) ∧ c.packets.Safe F Y b z

def work (K : ℕ) :=
  let η := c.fit.run F (Y.1 0)
  UniformColors.setupWork n K + c.fit.work + c.lists.work S a η +
    c.packets.work (c.lists.run S a η)

end Program

/-- Transport only aligns the seed type. The second stage is built from
the actual register value returned by the finite cutoff scan. -/
def code (F : Classes ℓ) (g : Cube.Given) (m p : ℕ) (h : Ready n K B₂) :
    Program ℓ m n p (walkCutoff n B₂) (n^K) :=
  h.stop ▸ generate ℓ m n p (UniformColors.Cutoff.run n B₂) (n^K)
    (NetFit.scale_pos F.δ F.R) g

omit [NeZero m] in
theorem code_eq (F : Classes ℓ) (g : Cube.Given) (m p : ℕ) (h : Ready n K B₂) :
    code F g m p h =
    generate ℓ m n p (walkCutoff n B₂) (n^K) (NetFit.scale_pos F.δ F.R) g := by
  have move (x y : ℕ) (e : x = y) :
      (e ▸ generate ℓ m n p x (n^K) (NetFit.scale_pos F.δ F.R) g :
        Program ℓ m n p y (n^K)) =
      generate ℓ m n p y (n^K) (NetFit.scale_pos F.δ F.R) g := by
    cases e
    rfl
  exact move _ _ h.stop

theorem correct (S : Setup F B₁) (g : Cube.Given) (h : Ready n K B₂)
    (hR : F.R + 1 < (n:ℝ)) (hj : 4^searchHorizon n ≤ n) {t : ℕ}
    (hlen : walkCutoff n B₂ + 1 ≤ n) (ht : 2^(walkCutoff n B₂ + 1) ≤ n^t)
    (a : CandidateNet.Info) (Y : GraphSample.Data m n p) (w : GraphRandom.SeedBits m n B₂ K) :
    let c := code F g m p h
    c.Safe S a Y w.1 w.2 ∧ c.run S a Y w.1 w.2 =
      (GraphRandom.rule S B₂ g K a n p).output (Y,w) ∧
    c.work S a Y K ≤ budget F m n p K (K+t+8) := by
  have hn : 0 < n := by omega
  obtain ⟨hp,hf⟩ := UniformPre.correct F hn
  obtain ⟨hs,he⟩ := hf (Y.1 0)
  obtain ⟨hs',he',hw⟩ := UniformCandidate.correct S g hn hR a (Y.1 0)
  obtain ⟨hs'',he'',hw'⟩ := UniformPacketRaw.correct (K := K) (B₂ := B₂) S g a Y w.1 w.2 hj hlen ht
  rw [code_eq]
  dsimp only [Program.Safe,Program.run,Program.work,generate]
  rw [he,he']
  exact ⟨⟨hs,hs',hs''⟩,he'',Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left hp _) hw) hw'⟩

theorem full (S : Setup F B₁) (hB : 0 < B₂) (hB' : B₂ < 1)
    (g : Cube.Given) (m K : ℕ) [NeZero m] :
    ∃ A d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ h : Ready n K B₂, ∀ p : ℕ,
      let c := code F g m p h
      ∀ (a : CandidateNet.Info) (Y : GraphSample.Data m n p) (w : GraphRandom.SeedBits m n B₂ K),
        c.Safe S a Y w.1 w.2 ∧ c.run S a Y w.1 w.2 =
          (GraphRandom.rule S B₂ g K a n p).output (Y,w) ∧
        c.work S a Y K ≤ A * (n+p+1)^d := by
  obtain ⟨t,ht⟩ := UniformLayout.eventually_ready K hB hB'
  obtain ⟨A,d,h⟩ := polynomial F m K (K+t+8)
  refine ⟨A,d,?_⟩
  filter_upwards [ht,GraphPacket.horizon_bound,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (F.R+1))] with n hn hj hR
  refine ⟨hn.1,fun p a Y w => ?_⟩
  obtain ⟨hs,he,hw⟩ := correct S g hn.1 hR hj hn.2.1 hn.2.2 a Y w
  exact ⟨hs,he,hw.trans (h n p)⟩

end
end GraphClustering.UniformFour
