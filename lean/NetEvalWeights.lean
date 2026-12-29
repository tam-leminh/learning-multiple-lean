module

public import NetEvalChecked
public import NetEvalPosterior

/-! Expression certificates for finite mixture weights and their
normalization. The bound permits recomputing every exponential and
factorial from scratch, counting even the construction of the integers
from zero and one. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval

open Degree

variable {ℓ n J k : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ}

abbrev Sample (ℓ : ℕ) := Param ℓ × Triple ℓ

inductive Slot (ℓ : ℕ) where
  | weight (i : Fin ℓ)
  | rate (i : Fin ℓ)
  | q (i : Fin ℓ)
  | r (i : Fin ℓ)
  | interaction

def input (x : Sample ℓ) : Slot ℓ → ℝ
  | .weight i => x.1.1 i
  | .rate i => x.1.2 i
  | .q i => x.2.1 i
  | .r i => x.2.2.1 i
  | .interaction => x.2.2.2

def Ready (n J : ℕ) (x : Sample ℓ) : Prop :=
  0 < n ∧ 0 < J ∧ ∃ δ R : ℝ, 0 < δ ∧ InBox δ R x.1 ∧ R < (n:ℝ)

def EnergyReady (n J : ℕ) (x : Sample ℓ) : Prop :=
  Ready n J x ∧ 0 < 1 - cg x.1 * x.2.2.2 ^ 2

def kernelWork (n J k : ℕ) := (n^J+1)^2 + (k+1)^2

def rowWork (ℓ n J k : ℕ) := (ℓ+1) * kernelWork n J k

def avgWork (ℓ n J k : ℕ) := (ℓ+1) * rowWork ℓ n J k

def totalWork (ℓ n J : ℕ) := (n+1) * avgWork ℓ n J n

theorem work_bounds (ℓ n J k : ℕ) :
    k + 1 ≤ kernelWork n J k ∧ kernelWork n J k ≤ rowWork ℓ n J k ∧
    ℓ + 1 ≤ rowWork ℓ n J k ∧ rowWork ℓ n J k ≤ avgWork ℓ n J k := by
  have h : k+1 ≤ kernelWork n J k := by
    unfold kernelWork
    exact le_trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (k+1)) (Nat.le_add_left ..)
  have hp : 0 < kernelWork n J k := by omega
  exact ⟨h, Nat.le_mul_of_pos_left _ (by omega : 0 < ℓ+1),
    Nat.le_mul_of_pos_right _ hp, Nat.le_mul_of_pos_left _ (by omega : 0 < ℓ+1)⟩

theorem rowWork_mono (ℓ n J : ℕ) {k m : ℕ} (h : k ≤ m) :
    rowWork ℓ n J k ≤ rowWork ℓ n J m := by
  unfold rowWork kernelWork
  gcongr

theorem avgWork_mono (ℓ n J : ℕ) {k m : ℕ} (h : k ≤ m) :
    avgWork ℓ n J k ≤ avgWork ℓ n J m :=
  Nat.mul_le_mul_left _ (rowWork_mono ℓ n J h)

theorem expApprox_checked {α X : Type*} {ρ : X → α → ℝ} {P : X → Prop}
    {f : X → ℝ} (hf : Checked ρ P f 1) (hn : ∀ x, P x → 0 < n) (J : ℕ) :
    Checked ρ P (fun x => expApprox n J (f x)) (6*(n^J+1)^2) := by
  have hd (x) (hx : P x) : 0 < ((n^J : ℕ) : ℝ) := by
    have := hn x hx
    positivity
  have h := (Checked.one ρ).sub (hf.div (Checked.nat ρ (n^J)) hd)
  refine (h.pow (n^J)).mono ?_
  generalize n^J = d
  nlinarith

theorem approxPhi_checked {α X : Type*} {ρ : X → α → ℝ} {P : X → Prop}
    {f : X → ℝ} (hf : Checked ρ P f 1) (hn : ∀ x, P x → 0 < n) (J k : ℕ) :
    Checked ρ P (fun x => approxPhi n J (f x) k) (6*kernelWork n J k) := by
  have h := (expApprox_checked hf hn J).mul (hf.pow k)
  refine (h.div (Checked.factorial ρ k) (fun _ _ => by positivity)).mono ?_
  unfold kernelWork
  generalize n^J = d
  nlinarith

theorem mean_checked (ℓ n J : ℕ) :
    Checked input (Ready n J) (fun x : Sample ℓ => mean x.1) (4*ℓ+1) := by
  refine (Checked.sum_fin (fun (x : Sample ℓ) (i : Fin ℓ) => x.1.1 i * x.1.2 i)
    (A := 3) ?_).mono (by omega)
  intro i
  exact (Checked.var input (.weight i)).mul (Checked.var input (.rate i))

theorem approxMass_checked (ℓ n J k : ℕ) :
    Checked input (Ready n J) (fun x : Sample ℓ => approxMass n J x.1 k)
      (9*rowWork ℓ n J k) := by
  have h (i : Fin ℓ) := approxPhi_checked
    (Checked.var (P := Ready n J) input (.rate i)) (n := n) (fun _ hx => hx.1) J k
  refine (Checked.sum_fin (fun (x : Sample ℓ) i => x.1.1 i * approxPhi n J (x.1.2 i) k)
    (fun i => (Checked.var input (.weight i)).mul (h i))).mono ?_
  have h₁ := (work_bounds ℓ n J k).1
  unfold rowWork
  nlinarith

variable [NeZero ℓ]

theorem Ready.mean_pos {x : Sample ℓ} (hx : Ready n J x) : 0 < mean x.1 := by
  obtain ⟨_,_,_,_,hδ,hη,_⟩ := hx
  exact Degree.mean_pos hδ hη

theorem Ready.mass_pos {x : Sample ℓ} (hx : Ready n J x) (k : ℕ) :
    0 < approxMass n J x.1 k := by
  obtain ⟨_,hJ,_,_,hδ,hη,hn⟩ := hx
  exact (approxMass_bounds hδ hη hn hJ k).1

theorem cg_checked (ℓ n J : ℕ) [NeZero ℓ] :
    Checked input (Ready n J) (fun x : Sample ℓ => cg x.1) (12*ℓ+3) := by
  have h := Checked.sum_fin (ρ := input) (P := Ready n J)
    (fun (x : Sample ℓ) i => x.1.1 i * x.1.2 i ^ 2)
    (A := 7) (fun i => (Checked.var input (.weight i)).mul
      ((Checked.var input (.rate i)).pow 2))
  exact (h.div (mean_checked ℓ n J) (fun _ hx => hx.mean_pos)).mono (by omega)

theorem approxSizeMass_checked (ℓ n J k : ℕ) [NeZero ℓ] :
    Checked input (Ready n J) (fun x : Sample ℓ => approxSizeMass n J x.1 k)
      (18*rowWork ℓ n J k) := by
  have h := (Checked.nat input k).mul (approxMass_checked ℓ n J k)
  refine (h.div (mean_checked ℓ n J) (fun _ hx => hx.mean_pos)).mono ?_
  have := work_bounds ℓ n J k
  omega

/-- Posterior computation uses real arithmetic for every requested
degree k. At admissible parameters every internal denominator is positive. -/
theorem approxPosterior_checked (n J k : ℕ) (i : Fin ℓ) :
    Checked input (Ready n J) (fun x : Sample ℓ => approxPosterior n J x.1 k i)
      (18*rowWork ℓ n J k) := by
  have h := approxPhi_checked (Checked.var (P := Ready n J) input (.rate i))
    (n := n) (fun _ hx => hx.1) J k
  refine (((Checked.var input (.weight i)).mul h).div
    (approxMass_checked ℓ n J k) (fun _ hx => hx.mass_pos k)).mono ?_
  have := work_bounds ℓ n J k
  omega

theorem approxAvg_checked (n J k : ℕ) (s : Fin ℓ → Slot ℓ) :
    Checked input (Ready n J)
      (fun x : Sample ℓ => approxAvg n J x.1 (fun i => input x (s i)) k)
      (21*avgWork ℓ n J k) := by
  refine (Checked.sum_fin
    (fun (x : Sample ℓ) i => approxPosterior n J x.1 k i * input x (s i))
    (fun i => (approxPosterior_checked n J k i).mul (Checked.var input (s i)))).mono ?_
  have h := (work_bounds ℓ n J k).2.2.1
  unfold avgWork
  nlinarith

end GraphClustering.NetEval
end
