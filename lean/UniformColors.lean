module

public import UniformBitsDraw
public import PathColorCircuitResult

/-! The degree of the polynomial for coloring is the same one used by
the approximation theorem. All words, including the ones after an
accepted word, are charged. A separate generator supplies the cutoff. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformColors

open Finset Path.Color
variable {j n L R T K P : ℕ}

/-- One circuit per color coordinate. The inputs are precisely the n
vertices' trials for each order and repetition. -/
structure Program (n L R T : ℕ) where
  code : (k : Fin L) → Fin R → Fin n → Fin (k.val+2) → Uniform.Expr (BitIndex n L R T)

/-- Construct the number of fair bits using integer arithmetic alone. -/
def seedSize (n L R T : ℕ) :=
  ∑ k : Fin L, R * (n * (T * UniformBits.width (k.val+1)))

theorem seed_eq (n L R T : ℕ) : seedSize n L R T = bitCount n L R T := by
  simp [seedSize,bitCount,UniformBits.width_eq]

theorem seed_card (n L R T : ℕ) :
    Fintype.card (Bits n L R T) = 2^seedSize n L R T := by
  rw [seed_eq,card_bits]

def addr (k : Fin L) (r : Fin R) (v : Fin n) (t : Fin T) (i : Fin (width (k.val+1))) :
    BitIndex n L R T := ⟨k,r,v,t,i⟩

noncomputable def input (z : Bits n L R T) (b : BitIndex n L R T) : ℝ :=
  bit (z b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)

def generate (n L R T : ℕ) : Program n L R T where
  code k r v a := UniformBits.drawExpr (k.val+1) 0 a (addr k r v)

namespace Program
variable (c : Program n L R T)

noncomputable def eval (z : Bits n L R T) (k : Fin L) (r : Fin R) (v : Fin n)
    (a : Fin (k.val+2)) : ℝ := (c.code k r v a).eval (input z)

def Safe (z : Bits n L R T) : Prop := ∀ k r v a, (c.code k r v a).safe (input z)

def work := seedSize n L R T + ∑ k, ∑ r, ∑ v, ∑ a, (c.code k r v a).cost
end Program

theorem draw_eq (z : Trial j T) (d : Fin (j+1)) :
    UniformBits.draw z d = draw z d := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [UniformBits.draw,draw,ih]
    rfl

theorem generate_eval (z : Bits n L R T) :
    (generate n L R T).eval z = fun k r v a => hot (bitDraws z k r v) a := by
  funext k r v a
  change (UniformBits.drawExpr (k.val+1) 0 a (addr k r v)).eval (input z) = _
  rw [UniformBits.drawExpr_eval (input z) (addr k r v) (z k r v) 0 a (fun _ _ => rfl),draw_eq]
  rfl

theorem generate_safe (z : Bits n L R T) : (generate n L R T).Safe z :=
  fun k r v a => UniformBits.drawExpr_safe (input z) (addr k r v) 0 a

def colorBound (n L R T : ℕ) := seedSize n L R T + UniformBits.colorCost n L R T

theorem work_le (n L R T : ℕ) : (generate n L R T).work ≤ colorBound n L R T :=
  Nat.add_le_add_left (UniformBits.colorCost_bound addr) _

theorem trial_le (L T : ℕ) : UniformBits.drawCost L T ≤ 3*(trialCost L T+2) := by
  unfold UniformBits.drawCost trialCost
  nlinarith [Nat.zero_le (T*L),Nat.zero_le (T*L^2)]

theorem estimate_le (n L T : ℕ) :
    n*(L+1)*UniformBits.drawCost L T ≤ 3*estimateCost n L (trialCost L T) := by
  have h : n ≤ 2^(L+1)*n^2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  calc
    _ ≤ (2^(L+1)*n^2)*(L+1)*(3*(trialCost L T+2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (trial_le L T)
    _ = 3*(2^(L+1)*n^2*((L+1)*(trialCost L T+2))) := by ring
    _ ≤ _ := by
      unfold estimateCost tableCost
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _))

theorem color_le (n L R T : ℕ) :
    UniformBits.colorCost n L R T ≤ 3*approxCost n L R (trialCost L T) := by
  calc
    _ = L * R * (n*(L+1)*UniformBits.drawCost L T) := by unfold UniformBits.colorCost; ring
    _ ≤ L * R * (3*estimateCost n L (trialCost L T)) :=
      Nat.mul_le_mul_left _ (estimate_le _ _ _)
    _ = 3 * drawCost n L R (trialCost L T) := by unfold drawCost; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem work_poly (hp : BitProgram n L K P) :
    (generate n L (n^K) n).work ≤ 87*n^P := by
  refine (work_le ..).trans ?_
  rw [colorBound,seed_eq]
  have h := hp.cost
  have hc := color_le n L (n^K) n
  omega

end GraphClustering.UniformColors
