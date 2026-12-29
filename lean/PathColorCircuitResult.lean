module

public import PathColorCircuitRate

/-! Appendix N, Step 7. A finite fair-bit implementation of the
uniform path approximation and its original error guarantee. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Cycle.Compute
open scoped Classical
namespace GraphClustering.Path.Color

open Filter Real
open scoped Topology
variable {n j L R T : ℕ} {Ω : Type} {S : Set (Ω → ℝ)}
variable {B : ℝ}


/-- The same straight-line program evaluates all ordered endpoint
pairs. Its bit inputs and arithmetic gates together fit the stated budget. -/
structure BitProgram (n L K P : ℕ) : Prop where
  cost : bitCount n L (n^K) n + approxCost n L (n^K) (trialCost L n) ≤ 29*n^P
  circuit : ∀ {Ω : Type} {S : Set (Ω → ℝ)} {d : Ω → Data n} {t : Ω → ℝ}
    {z : Ω → Bits n L (n^K) n},
    (∀ i j, (fun x => centered (d x) i j) ∈ S) →
    BitInputs S z → t ∈ S →
    FitsAll S (approxCost n L (n^K) (trialCost L n)) 0
      (fun e : Fin n × Fin n => fun x =>
        approximate (d x) (bitDraws (z x)) (t x) e.1 e.2)

theorem bitTransfer {M : ℝ} (hn : 2 ≤ n) :
    (n:ℝ)^(-(M+1)) + (n:ℝ)^(-(M+1)) ≤ (n:ℝ)^(-M) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  rw [neg_add, Real.rpow_add hpos, Real.rpow_neg hpos.le 1, Real.rpow_one,
    ← add_mul, ← div_eq_mul_inv, div_le_iff₀ hpos, ← two_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem bit_path_transfer (d : Data n) (ε : ℝ) (T R L : ℕ) :
    avg (fun z : Bits n L R T =>
      if ∃ t, |t| ≤ 1 ∧ ε < pathError d (bitDraws z) t then 1 else 0) ≤
      avg (fun C : Draws n L R =>
        if ∃ t, |t| ≤ 1 ∧ ε < pathError d C t then 1 else 0) + bitError n L R T := by
  have ht := bitDraws_test (n := n) (L := L) (R := R) T
    (fun C => if ∃ t, |t| ≤ 1 ∧ ε < pathError d C t then 1 else 0)
    (fun _ => by split <;> norm_num)
  rw [add_comm]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans ht)

/-- Full Step 7 color computation with a deterministic cap of n words
per color. The words consist of independent fair bits. The statistical event is
simultaneous in t on the same graph and auxiliary draws. -/
theorem polynomial_bit_approximation {δ : ℝ} (hδ : 0 < δ)
    (R : ℝ) (hB : 0 < B) (hB' : B < 1) (M : ℝ) :
    ∃ b K P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ L, previousFails B n L →
      (∀ (ℓ : ℕ) (η : Degree.Param ℓ) (τ : ℝ), Degree.InBox δ R η → |τ| ≤ 1 →
        Degree.graphAvg (n := n) η τ (fun g =>
          if bad L (R^2/δ) ((n:ℝ)^b) g then 1 else 0) ≤ (n:ℝ)^(-M)) ∧
      (∀ (g : Degree.Graph n), Upper g → ¬bad L (R^2/δ) ((n:ℝ)^b) g →
        ∀ (ℓ : ℕ) (θ : Degree.Param ℓ), Degree.InBox δ R θ → ∀ J : Fin n → Fin ℓ,
          avg (fun z : Bits n L (n^K) n =>
            if ∃ t, |t| ≤ 1 ∧ ((n:ℝ)^4)⁻¹ < pathError (fromGraph θ g J) (bitDraws z) t
            then 1 else 0) ≤ (n:ℝ)^(-M)) ∧
      BitProgram n L K P := by
  obtain ⟨b,K,_,hstat⟩ := polynomial_approximation hδ R hB hB' (M+1)
  obtain ⟨P,hpc⟩ := bitProgram_bounds hB hB' K (M+1)
  refine ⟨b,K,P,?_⟩
  filter_upwards [hstat,hpc,eventually_ge_atTop 2] with n hs hp hn
  intro L hL
  obtain ⟨hgraph,hcond,_⟩ := hs L hL
  obtain ⟨hcost,herr⟩ := hp L hL
  refine ⟨?_,?_,⟨hcost, fun hW hz ht => fitsAll_bit_approximate hW hz ht⟩⟩
  · intro ℓ η τ hη hτ
    exact (hgraph ℓ η τ hη hτ).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith))
  · intro g hu hg ℓ θ hθ J
    exact (bit_path_transfer _ _ _ _ _).trans
      ((add_le_add (hcond g hu hg ℓ θ hθ J) herr).trans (bitTransfer hn))

end GraphClustering.Path.Color
end
