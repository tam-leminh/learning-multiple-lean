module

public import UniformThreshold
public import UniformAttenuation
public import UniformFourth
public import UniformProbe

/-! One trial of the matrix test after path normalization. The generator
takes the column count and the finite attenuation index. The design
parameters and the realized inputs enter only during evaluation. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDecision

open TrialSearch GraphSweepCost
variable {n p : ℕ}

structure Program (n p : ℕ) where
  threshold : Uniform.Threshold.Program n
  attenuation : UniformAttenuation.E
  guard : UniformFourth.E n
  probe : UniformProbe.Program n p

def generate (p : ℕ) (i : Fin (n+1)) : Program n p :=
  ⟨Uniform.Threshold.generate n, UniformAttenuation.generate i, UniformFourth.generate n,
    UniformProbe.program n p⟩

namespace Program

variable (P : Program n p) (K Λ c₂ : ℝ) (t : Params) (z : ℝ) (H : Path.Mat n)
  (x : Probe.E p) (Y Z : Angular.Data n p)

noncomputable def run : Bool :=
  let a := P.threshold.run (Uniform.Threshold.design t c₂)
  let M := UniformAttenuation.run P.attenuation Λ Y Z
  UniformFourth.run P.guard z K H &&
    P.probe.run t.D a.r a.threshold a.u a.w (fun i j => H i j) (fun j => x j) M

def Safe : Prop :=
  let a := P.threshold.run (Uniform.Threshold.design t c₂)
  let M := UniformAttenuation.run P.attenuation Λ Y Z
  P.threshold.Safe (Uniform.Threshold.design t c₂) ∧
    (∀ i j, P.attenuation.safe (UniformAttenuation.input Λ (Y (i,j)) (Z (i,j)))) ∧
    P.guard.safe (UniformFourth.input z K H) ∧
    P.probe.safe t.D a.r a.u a.w (fun i j => H i j) (fun j => x j) M

/-- Both sides of the conjunction are charged. The final summands cover
the matrix writes, four parameter writes, two test flags, the conjunction
and the output bit. -/
noncomputable def work (t : Params) (c₂ : ℝ) : ℕ :=
  let a := P.threshold.run (Uniform.Threshold.design t c₂)
  P.threshold.work + n*p*P.attenuation.ops + (P.guard.ops+1) +
    P.probe.work a.u a.w + (n*p+8)

end Program

def budget (n p : ℕ) :=
  256*(n+1)^2 + UniformAttenuation.work n p + UniformFourth.work n +
    UniformProbe.budget n p + (n*p+8)

theorem budget_poly : Poly budget :=
  let hs := (const 256).mul ((rows.add (const 1)).pow 2)
  (((hs.add UniformAttenuation.work_poly).add UniformFourth.work_poly).add
    UniformProbe.budget_poly).add ((rows.mul cols).add (const 8))

theorem work_le (p : ℕ) (i : Fin (n+1)) (t : Params) (c₂ : ℝ) :
    (generate p i).work t c₂ ≤ budget n p :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Uniform.Threshold.work_quadratic n) (UniformAttenuation.work_le i p))
    (UniformFourth.work_le n)) (UniformProbe.work_le n p _ _)) _

theorem entries_operator (H : Path.Mat n) :
    UniformProbe.entries (Replicate.operator H) = fun i j => H i j :=
  UniformClip.entries_operator H

theorem attenuation_eq (i : Fin (n+1)) (Λ : ℝ) (Y Z : Angular.Data n p) :
    UniformAttenuation.run (UniformAttenuation.generate i) Λ Y Z =
      UniformProbe.entries (attenuated (level Λ i) Y Z) :=
  UniformAttenuation.run_eq i Λ Y Z

theorem safe (i : Fin (n+1)) (K Λ c₂ : ℝ) (t : Params) (z : ℝ) (H : Path.Mat n)
    (x : Probe.E p) (Y Z : Angular.Data n p) (hn : 0 < n) (hΛ : 1 ≤ Λ) :
    (generate p i).Safe K Λ c₂ t z H x Y Z := by
  refine ⟨Uniform.Threshold.safe t c₂ n, fun _ _ =>
    UniformAttenuation.generate_safe hn hΛ i _ _, UniformFourth.generate_safe _, ?_⟩
  dsimp only [generate]
  rw [attenuation_eq,← entries_operator H]
  exact UniformProbe.safe (Replicate.operator H) x (attenuated (level Λ i) Y Z) _ _ _ _

theorem run_eq (i : Fin (n+1)) (K Λ c₂ : ℝ) (t : Params) (z : ℝ) (H : Path.Mat n)
    (x : Probe.E p) (Y Z : Angular.Data n p) (hs : H.IsSymm)
    (ht : steps t n (dyadic c₂ n) ≤ n) :
    (generate p i).run K Λ c₂ t z H x Y Z = true ↔
      1/2 ≤ z ∧ (H^4).trace ≤ K*n ∧
        accepts t (dyadic c₂ n) (Replicate.operator H) x (attenuated (level Λ i) Y Z) := by
  let a := Uniform.Threshold.output t c₂ n
  change (UniformFourth.run (UniformFourth.generate n) z K H &&
    (UniformProbe.program n p).run t.D a.r a.threshold a.u a.w
      (fun i j => H i j) (UniformProbe.row x)
      (UniformAttenuation.run (UniformAttenuation.generate i) Λ Y Z)) = true ↔ _
  unfold a
  rw [Bool.and_eq_true,UniformFourth.run_eq,and_assoc,Uniform.Threshold.r_eq,
    Uniform.Threshold.threshold_eq,Uniform.Threshold.u_eq,Uniform.Threshold.w_eq,
    attenuation_eq,← entries_operator H]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    UniformProbe.run_eq (Replicate.symm_operator hs) x (attenuated (level Λ i) Y Z) t _ ht

end GraphClustering.UniformDecision
