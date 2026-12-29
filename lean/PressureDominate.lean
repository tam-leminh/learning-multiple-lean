module

public import PressureClip

/-! Bound the full pairing and feature weight before the second latent integration. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.Degree GraphClustering.PairTest
open scoped ENNReal
variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {P : Population ℓ}
variable {d : Fin n → ℕ} {v : Fin n → ℝ}
variable {m : ℕ} {s : Fin n → Bool} {j : Fin n → Label ℓ}
variable {τ σ K L ε γ M : ℝ}
variable {Q : Population ℓ} {b₀ S : ℝ}


theorem pairedMesh_eq (d : Fin n → ℕ) (s : Fin n → Bool) (m : ℕ) (ρ b : ℝ)
    (v : Fin n → ℝ) (j : Fin n → Label ℓ) (t : Fin n → ℝ) :
    pairedMesh d s m ρ b v j t =
      ENNReal.ofReal (meshSum ρ n (fun x => exp (value ρ m (tag d s j) x)) *
        exp (interactionSum v b s j t)) := by
  unfold pairedMesh meshSum symmetricEval paired
  rw [sum_mul,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine sum_congr rfl fun i _ => ?_
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]

def BalancedSigns (d : Fin n → ℕ) (s : Fin n → Bool) (K : ℝ) :=
  |∑ i, (d i:ℝ)*bit (s i)| ≤ K*√(size d)

theorem balanced_of_signs (hl : 0 < size d) (hs : BalancedSigns d s K)
    (hj : BalancedSigns d (fun i => (j i).2) K) :
    Balanced (emp (size d) (hist (tag d s j))) (K/√(size d)) := by
  have hu (z : Fin n → Bool) (h : BalancedSigns d z K) :
      |(∑ i : Stub d, bit (z i.1))/(size d:ℝ)| ≤ K/√(size d) := by
    rw [sum_stub d (fun i => bit (z i)),abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (size d)),
      div_le_iff₀ (by positivity)]
    exact h.trans_eq (by
      rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_assoc,
        Real.mul_self_sqrt (by positivity)])
  rw [PairCount.Balanced,avg_emp,avg_emp]
  exact ⟨hu _ hs,hu _ hj⟩

theorem meshCost_pos (hd : 0 < δ) (K L : ℝ) : 0 < meshCost δ K L :=
  mul_pos (cost_pos hd _) (exp_pos _)

def pairAvg (m : ℕ) (d : Fin n → ℕ) (s : Fin n → Bool) (j : Fin n → Label ℓ)
    (τ σ : ℝ) :=
  permutationMass m (interaction τ σ) (tag d s j) / (size d).factorial

theorem mesh_domination {t : Fin n → ℝ}
    (hn : 0 < n) (hl : 0 < size d) (hL : (size d:ℝ) ≤ L*n) (hm : 2*m = size d)
    (hs : BalancedSigns d s K) (hj : BalancedSigns d (fun i => (j i).2) K)
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hu : |σ| ≤ 1-δ) (hr : δ ≤ ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ)
    (hclip : interactionSum v b s j t ≤ interactionSum v b₀ s j t + n*S*(b^2-b₀^2)/2) :
    ENNReal.ofReal (pairAvg m d s j τ σ * exp (interactionSum v b s j t)) ≤
      ENNReal.ofReal (meshCost δ K L * exp (n*S*(b^2-b₀^2)/2)) *
        pairedMesh d s m ρ b₀ v j t := by
  have h := pairing_mesh hn hl hL hm (stub_card d) (tag d s j)
    (balanced_of_signs hl hs hj) hd ht hu hr hr' he
  let U := meshSum ρ n (fun x => exp (value ρ m (tag d s j) x))
  have hp := meshCost_pos hd K L
  have hU : 0 ≤ U := sum_nonneg fun _ _ => add_nonneg (exp_pos _).le (exp_pos _).le
  have hh : pairAvg m d s j τ σ ≤ meshCost δ K L * U := by
    rw [pairAvg,div_le_iff₀ (by positivity)]
    exact h.trans_eq (by unfold U; ring)
  rw [pairedMesh_eq,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hv := exp_le_exp.mpr hclip
  rw [exp_add] at hv
  exact (mul_le_mul hh hv (exp_pos _).le (mul_nonneg hp.le hU)).trans_eq
    (by unfold U; ring)

end GraphClustering.Pressure
end
