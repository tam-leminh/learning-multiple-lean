module

public import UniformRateBase

/-! Joint error for the finite word and approximate posterior. The same
precision exponent suffices for both, uniformly over all degree rows. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.UniformWalk.Rate

open GraphSample
variable {n j : ℕ} {M : ℝ}

def penalty (ℓ : ℕ) (R : ℝ) : ℝ := ℓ * (1+ℓ*R^2)

theorem penalty_pos (ℓ : ℕ) [NeZero ℓ] (R : ℝ) : 0 < penalty ℓ R := by
  have h := NeZero.pos ℓ
  unfold penalty
  positivity

def wordBound (ℓ n j : ℕ) (R : ℝ) :=
  (ℓ:ℝ) * (1 / (BitPosterior.N (n^j):ℝ) + ℓ * (R^2/(n:ℝ)^j))

theorem total_error (ℓ : ℕ) (R : ℝ) (hn : 0 < n) (hj : M+1 ≤ (j:ℝ)) :
    (n:ℝ) * wordBound ℓ n j R ≤ penalty ℓ R * (n:ℝ)^(-M) := by
  have hN : n^j ≤ BitPosterior.N (n^j) :=
    (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (n^j)).trans
      ((Nat.le_succ _).trans (BitPosterior.N_bounds (n^j)).1)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by positivity
  have he : 1/(BitPosterior.N (n^j):ℝ) ≤ 1/(n:ℝ)^j :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hN)
  have hh : (n:ℝ)/(n:ℝ)^j ≤ (n:ℝ)^(-M) := by
    calc
      _ = (n:ℝ)^((1:ℝ)-j) := by rw [Real.rpow_sub h₀,Real.rpow_one,Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [hj])
  unfold wordBound penalty
  calc
    _ ≤ (n:ℝ) * (ℓ * (1/(n:ℝ)^j + ℓ * (R^2/(n:ℝ)^j))) := by gcongr
    _ = (ℓ:ℝ)*(1+ℓ*R^2) * ((n:ℝ)/(n:ℝ)^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

end GraphClustering.UniformWalk.Rate
end
