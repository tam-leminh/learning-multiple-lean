module

public import UniformPre
public import UniformCandidate

/-! The list algorithm takes the observed degree vector and the supplied
parameter values. The grid scale is fixed once for the class. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformLists

open Degree Inference Cube CandidateNet Filter
variable {ℓ n : ℕ} {B : ℝ} {F : Classes ℓ}

structure Program (ℓ n : ℕ) where
  pre : Pre ℓ n
  search : Given → UniformCandidate.Program ℓ n

def generate (ℓ n : ℕ) [NeZero ℓ] {d : ℕ} (hd : 0 < d) : Program ℓ n :=
  ⟨UniformPre.prefixCode ℓ n hd,UniformCandidate.generate ℓ n⟩

namespace Program
variable [NeZero ℓ] (c : Program ℓ n) (S : Setup F B) (g : Given)
  (a : CandidateNet.Info) (d : Fin n → ℝ)

noncomputable def run := (c.search g).run S a (c.pre.output F d)

def Safe : Prop := c.pre.Safe F d ∧ (c.search g).Safe S a (c.pre.output F d)

/-- The same fitted registers are used at every search level. -/
noncomputable def work := c.pre.ops + (c.search g).work S a (c.pre.output F d)

end Program

noncomputable def budget (F : Classes ℓ) (n : ℕ) :=
  preCost F * (n+1)^bound ℓ + UniformCandidate.budget ℓ n

open GraphSweepCost (Poly const rows)

theorem budget_poly (F : Classes ℓ) : Poly (fun n _ => budget F n) :=
  ((const (preCost F)).mul ((rows.add (const 1)).pow (bound ℓ))).add
    (UniformCandidate.polynomial ℓ)

variable [NeZero ℓ]

theorem correct (S : Setup F B) (hn : 0 < n) (hR : F.R+1 < (n:ℝ))
    (G : Graph n) (g : Given) (a : CandidateNet.Info) :
    let c := generate ℓ n (NetFit.scale_pos F.δ F.R)
    let d := degreeInput G
    c.Safe S g a d ∧ c.work S g a d ≤ budget F n ∧
      c.pre.output F d = fit F G ∧ c.run S g a d = GraphSweep.rows S g a G := by
  intro c d
  obtain ⟨hw,h⟩ := UniformPre.prefix_correct F hn
  obtain ⟨hs,he⟩ := h G
  have hfit : c.pre.output F d = fit F G := he
  obtain ⟨hs',he',hw'⟩ := UniformCandidate.correct S g hn hR a G
  rw [Program.Safe,Program.work,Program.run,hfit]
  exact ⟨⟨hs,hs'⟩,Nat.add_le_add hw hw',rfl,he'⟩

theorem polynomial (S : Setup F B) :
    ∃ A D : ℕ, ∀ᶠ n : ℕ in atTop,
      let c := generate ℓ n (NetFit.scale_pos F.δ F.R)
      ∀ (G : Graph n) (g : Given) (a : CandidateNet.Info),
        let d := degreeInput G
        c.Safe S g a d ∧ c.work S g a d ≤ A * (n+1)^D ∧
          c.pre.output F d = fit F G ∧ c.run S g a d = GraphSweep.rows S g a G := by
  obtain ⟨A,D,h⟩ := budget_poly F
  refine ⟨A,D,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (F.R+1))]
    with n hn hR
  intro c G g a d
  obtain ⟨hs,hw,he⟩ := correct S hn hR G g a
  exact ⟨hs,hw.trans (h n 0),he⟩

end GraphClustering.UniformLists
