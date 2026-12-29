module

public import TrialCostAccept
public import GraphPacketInput
public import TrialSearchBase

/-! The fitted grid supplies candidate coordinates from a fixed table of polynomial size. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialCost

open Degree LocalLaw Inference GraphSample TrialSearch Probe Real
open scoped RealInnerProductSpace
variable {ℓ n p k P : ℕ} [NeZero ℓ] {B : ℝ} {F : Classes ℓ}


abbrev Sample (ℓ n p k : ℕ) (B : ℝ) := TrialSearch.Raw n p × TrialSearch.Seed ℓ n p k B

abbrev Wire (ℓ n p k : ℕ) (B : ℝ) := GraphPacket.Wire ℓ 1 n p k B ⊕
  (Fin n × Fin p) ⊕ (Slot ℓ n × Fin p)

def packet (w : Sample ℓ n p k B) (d : Triple ℓ) : GraphPacket.Input ℓ 1 n p k B :=
  ⟨w.1,w.2.1,fun _ => w.2.2.1,d⟩

def wires (ξ : Param ℓ) (w : Sample ℓ n p k B) : Wire ℓ n p k B → ℝ
  | .inl i => (packet w (0,0,0)).wires (fun _ => ξ) i
  | .inr (.inl ij) => w.2.2.2.1 ij
  | .inr (.inr sj) => w.2.2.2.2 sj.1 sj.2

def fit (F : Classes ℓ) (w : Sample ℓ n p k B) := CandidateNet.fit F (w.1.1 0)

def source (F : Classes ℓ) (w : Sample ℓ n p k B) := wires (fit F w) w

def regs (F : Classes ℓ) (n p k : ℕ) (B : ℝ) : Set (Sample ℓ n p k B → ℝ) :=
  GraphPacket.inputs (source F)

theorem wire (F : Classes ℓ) (i : Wire ℓ n p k B) :
    (fun w => source F w i) ∈ regs F n p k B := ⟨i,rfl⟩

def keyCost (F : Classes ℓ) (n : ℕ) :=
  let D := BitPosterior.gridCoeff F * n^(2*ℓ-1)
  D * (D * 3 + 2)

theorem table (F : Classes ℓ) (hn : 0 < n) (r : Param ℓ → ℝ) :
    Can (regs F n p k B) (keyCost F n) (fun w => r (fit F w)) := by
  have hbox : {η : Param ℓ | InBox F.δ F.R η}.Nonempty :=
    F.nonempty.mono fun _ hη => F.box _ hη
  obtain ⟨_,T,hT,_,he⟩ := UniformFit.fit_grid F.positive (CandidateNet.limits F).1 hbox n hn
  refine Can.ofFits (BitPosterior.table (a := fit F) (S := regs F n p k B) hT (fun _ => he _) ?_ r)
  intro u v huv
  by_cases h : u.1 = v.1
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show u.2 ≠ v.2 from fun e => huv (Prod.ext h e))
    exact ⟨fun x => x.2 i,wire F (.inl (.rate 0 i)),hi⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact ⟨fun x => x.1 i,wire F (.inl (.weight 0 i)),hi⟩

def trial (F : Classes ℓ) (j : Slot ℓ n) (w : Sample ℓ n p k B) :=
  packet w (candidate (fit F w) j.2)

def trialCost (F : Classes ℓ) (n : ℕ) := (ℓ+(ℓ+1)) * keyCost F n

theorem trial_registers (F : Classes ℓ) (hn : 0 < n) (j : Slot ℓ n) :
    ∃ T, Run (regs F n p k B) (trialCost F n) T ∧ GraphPacket.regs F (trial F j) ⊆ T := by
  let r : Fin ℓ ⊕ Fin ℓ ⊕ Unit → Param ℓ → ℝ
    | .inl i, ξ => (candidate ξ j.2).1 i
    | .inr (.inl i), ξ => (candidate ξ j.2).2.1 i
    | .inr (.inr _), ξ => (candidate ξ j.2).2.2
  obtain ⟨T,ht,h⟩ := Can.all _ (fun i => table (p := p) (k := k) (B := B) F hn (r i))
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at ht
  refine ⟨T,ht,?_⟩
  rintro _ ⟨i,rfl⟩
  cases i <;> simp only [GraphPacket.Input.source,trial,packet,GraphPacket.Input.wires]
  case graph a ij => exact ht.inputs (wire F (.inl (.graph a ij)))
  case weight a i =>
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    exact ht.inputs (wire F (.inl (.weight 0 i)))
  case rate a i =>
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    exact ht.inputs (wire F (.inl (.rate 0 i)))
  case feature a i j => exact ht.inputs (wire F (.inl (.feature a i j)))
  case aux a i l => exact ht.inputs (wire F (.inl (.aux a i l)))
  case color a i j v t l => exact ht.inputs (wire F (.inl (.color a i j v t l)))
  case q i => exact h (.inl i)
  case h i => exact h (.inr (.inl i))
  case t => exact h (.inr (.inr ()))

theorem outer_e (i : Fin n) (j : Fin p) :
    Probe.outer (e i) (e j) = EuclideanSpace.single (i,j) 1 := by
  ext ⟨a,b⟩
  by_cases h : b = j <;> simp [Probe.outer,e,PiLp.single_apply,h]

theorem matrix_e (z : Angular.Data n p) (i : Fin n) (j : Fin p) :
    Probe.matrix z (e j) i = z (i,j) := by
  rw [← e_inner, real_inner_comm,Probe.matrix_pair,outer_e]
  simp [EuclideanSpace.inner_single_right]

theorem attenuation (F : Classes ℓ) (σ : ℝ) :
    Mat (regs F n p k B) 3 (fun w => attenuated σ (w.1.2 0) w.2.2.2.1) := by
  intro i j
  have h₁ := (Can.const _ (√√σ)).mul (Can.input
    (wire (n := n) (p := p) (k := k) (B := B) F (.inl (.feature 0 i j))))
  have h₂ := (Can.const _ (√(1-√σ))).mul (Can.input
    (wire (n := n) (p := p) (k := k) (B := B) F (.inr (.inl (i,j)))))
  exact (h₁.add h₂).congr (fun w => (matrix_e (√√σ • (w.1.2 0) + √(1-√σ) • w.2.2.2.1) i j).symm)

theorem direction (F : Classes ℓ) (j : Slot ℓ n) :
    Vec (regs F n p k B) 0 (fun w => w.2.2.2.2 j) :=
  fun i => Can.input (wire F (.inr (.inr (j,i))))

end GraphClustering.TrialCost
end
