module

public import UniformOrders
public import UniformSlotMatrix
public import UniformFeatureLower

/-! A single algorithm for the corrected scores. The scalar code uses
table subroutines. Every call is charged, even for repeated requests. -/

@[expose] public section
namespace GraphClustering.Uniform.Score
open GraphClustering.Cycle GraphClustering.Cycle.Compute

variable {n p M B : ℕ}

abbrev Input (n p : ℕ) := Slot (Fin n) (Fin p)

def work : Input n p → ℕ
  | .scale => 1
  | .num t k z w => numWork t k z w
  | .den t k z => denWork t k z
  | .feature k _ => (FeatureProgram.generate k).charge

noncomputable def run (X : ScoreInput n p) (root : ℝ) : Input n p → ℝ
  | .scale => root
  | .num t k z w => numRun X.H (fun e => X.Y e.1 e.2) t k z w
  | .den t k z => denRun X.H (fun e => X.Y e.1 e.2) t k z
  | .feature k z => (FeatureProgram.generate k).execute.1 z

def safe (X : ScoreInput n p) : Input n p → Prop
  | .scale => 0 ≤ (n:ℝ)*p
  | .num t k z w => numSafe X.H (fun e => X.Y e.1 e.2) t k z w
  | .den t k z => denSafe X.H (fun e => X.Y e.1 e.2) t k z
  | .feature k _ => (FeatureProgram.generate k).safe

theorem run_safe (X : ScoreInput n p) (i : Input n p) : safe X i := by
  cases i with
  | scale => exact mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg p)
  | num _ _ _ _ => exact num_safe ..
  | den _ _ _ => exact den_safe ..
  | feature _ _ => exact FeatureProgram.generate_safe _

theorem run_eq (X : ScoreInput n p) :
    run X (Real.sqrt ((n:ℝ)*p)) = inputs X := by
  funext i
  cases i with
  | scale => simp [run,inputs,read,cycleScale]
  | num t k z w => exact numRun_eq X.H (fun e => X.Y e.1 e.2) t k z w
  | den t k z => exact denRun_eq X.H (fun e => X.Y e.1 e.2) X.symmetric t k z
  | feature k z =>
    have h := (FeatureProgram.generate k).execute_eq
    exact congrFun ((congrArg Prod.fst h).trans (FeatureProgram.generate_weights k)) z

theorem work_le (hB : 10 ≤ B) (hd : 2*(n+p) ≤ B) (i : Input n p) (hi : valid B i) :
    work i ≤ B^76 := by
  have ha : 2*(Fintype.card (Fin n)+Fintype.card (Fin p)) ≤ B := by simpa using hd
  have h : B^8 ≤ B^76 := Nat.pow_le_pow_right (by omega) (by decide)
  cases i with
  | scale => exact Nat.one_le_pow _ _ (by omega)
  | num t k z w => exact (num_work hB ha t k z w hi).trans h
  | den t k z => exact (den_work hB ha t k z hi).trans h
  | feature k z =>
    have hk : k+1 ≤ B := hi
    rw [show 76 = 2*38 by decide,pow_mul]
    exact (FeatureProgram.generate k).charge_le.trans
      (FeatureProgram.generate_cost k (by nlinarith) (by nlinarith))

end GraphClustering.Uniform.Score
