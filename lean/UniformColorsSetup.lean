module

public import UniformColorsCutoff

/-! The walk cutoff and the repetition count from n and fixed design
parameters. The final bound uses just the counting lemmas for the tables. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformColors

open Filter Path.Basis Path.Color NetEval
open UniformDyadic (natExpr natExpr_eval natExpr_ops natExpr_safe
  power power_eval power_ops power_safe)
variable {n L K a : ℕ} {B : ℝ}

/-- The size of the repetition loop, also available as a real scalar. -/
def repetitions (n K : ℕ) : Expr Unit := power (natExpr n) K

theorem repetitions_eval (n K : ℕ) (B : ℝ) :
    (repetitions n K).eval (fun _ => B) = ((n^K : ℕ):ℝ) := by
  rw [repetitions,power_eval,natExpr_eval,Nat.cast_pow]

theorem repetitions_safe (n K : ℕ) (B : ℝ) : (repetitions n K).safe (fun _ => B) :=
  power_safe (natExpr_safe ..) _

theorem repetitions_ops (n K : ℕ) : (repetitions n K).ops = K*(2*n+2)+1 := by
  rw [repetitions,power_ops,natExpr_ops]

def setupWork (n K : ℕ) := (Cutoff.program n).ops + (repetitions n K).ops

theorem setup_bound (n K : ℕ) : setupWork n K ≤ (17+2*K)*(n+1)^2 := by
  rw [setupWork,repetitions_ops]
  nlinarith only [Cutoff.program_ops n, Nat.zero_le (K*n^2), Nat.zero_le (K*n),
    Nat.zero_le n, Nat.zero_le (n^2)]

theorem setup (K : ℕ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Cutoff.run n B = walkCutoff n B ∧
      (Cutoff.program n).eval (fun _ => B) = (walkCutoff n B : ℝ) ∧
      (repetitions n K).eval (fun _ => B) = ((n^K : ℕ):ℝ) ∧
      (Cutoff.program n).safe (fun _ => B) ∧
      (repetitions n K).safe (fun _ => B) ∧
      setupWork n K ≤ (17+2*K)*(n+1)^2 := by
  filter_upwards [Cutoff.eventually_eq B] with n hn
  exact ⟨hn, (Cutoff.program_run n B).trans (congrArg Nat.cast hn), repetitions_eval ..,
    Cutoff.program_safe .., repetitions_safe .., setup_bound ..⟩

theorem work_direct (K : ℕ) (hlen : L+1 ≤ n) (ht : 2^(L+1) ≤ n^a) :
    (generate n L (n^K) n).work ≤ 87*n^(K+a+8) := by
  refine (work_le ..).trans ?_
  rw [colorBound,seed_eq]
  have h := total_bit_cost K hlen ht
  have hc := color_le n L (n^K) n
  omega

/-- With all color decisions materialized, even the unused input bits
and unused output registers are counted. The fixed exponent a applies
to all sufficiently large sizes and every realization of the bits. -/
theorem all_orders (K : ℕ) (h₀ : 0 < B) (h₁ : B < 1) :
    ∃ a : ℕ, ∀ᶠ n : ℕ in atTop,
      let L := walkCutoff n B
      let p := generate n L (n^K) n
      Cutoff.run n B = L ∧
      (Cutoff.program n).safe (fun _ => B) ∧
      (repetitions n K).safe (fun _ => B) ∧
      (repetitions n K).eval (fun _ => B) = ((n^K : ℕ):ℝ) ∧
      seedSize n L (n^K) n = bitCount n L (n^K) n ∧
      seedSize n L (n^K) n ≤ n^(K+4) ∧
      setupWork n K + p.work ≤ (17+2*K)*(n+1)^2 + 87*n^(K+a+8) ∧
      ∀ z : Bits n L (n^K) n,
        p.Safe z ∧ p.eval z = fun k r v c => hot (bitDraws z k r v) c := by
  obtain ⟨a,ha⟩ := table_length_power h₀ h₁
  refine ⟨a,?_⟩
  filter_upwards [ha,setup K B] with n h hs
  intro L p
  obtain ⟨hlen,ht⟩ := h L (walkCutoff_spec n h₀ h₁).2.2
  obtain ⟨hr,_,he,hc,hrep,hw⟩ := hs
  exact ⟨hr,hc,hrep,he,seed_eq ..,(seed_eq ..).trans_le (bitCount_poly K hlen),
    Nat.add_le_add hw (work_direct K hlen ht),fun z => ⟨generate_safe z,generate_eval z⟩⟩

end GraphClustering.UniformColors
