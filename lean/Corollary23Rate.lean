module

public import CouplingRate

/-! Corollary 23(i). The same comparison holds for all tolerances under one coupling at each dimension. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {P t v C L D α u η q R : ℝ} {n M : ℕ} {T : ℕ → ℝ}


/-- The array can include coordinates on different replicates or any
number using the same replicate. P and the growth coefficient D are fixed. -/
theorem corollary23_rate (hP : 0 < P) (hC : 1 ≤ C) (hα : 0 ≤ α) (D : ℝ)
    (ht : Tendsto T atTop atTop) (ht' : ∀ᶠ n in atTop, T n ≤ log n/6) :
    ∀ᶠ n in atTop, ∀ {I σ κ : Type}
      [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
      [Fintype κ] [DecidableEq κ] [Nonempty κ]
      (A : I → Coordinate (Fin n) κ) (s : I → σ),
      Diag.Aspect (Fin n) κ C →
      (∀ i, Diag.Hyp (cutoff P (T n)) C ((log n)^α) (A i)) →
      (Fintype.card I : ℝ) ≤ exp (D*eighth (T n)) →
      ∃ ρ, Coupled ρ ∧ ∀ u : ℝ, 0 < u →
        ρ.real (failure (cutoff P (T n)) A s u) ≤
          coefficient C u * exp (-P * quarter (T n) / 4) := by
  have h22 := lemma22 (M := fun n => cutoff P (T n)) hC zero_lt_one hα
    (err_decay hP ht ht' α 5)
  filter_upwards [h22,err_bound hP ht ht' α 0,ht.eventually (growth hP D),
    log_inf.eventually (eventually_ge_atTop 2),
    ((reserve_inf hP).comp ht).eventually (eventually_ge_atTop 0)]
    with n hh ha hq hl hr
  intro I σ κ _ _ _ _ _ _ _ A s h1 h2 h3
  rw [pow_zero,mul_one] at ha
  obtain ⟨ρ,hρ,he⟩ := simultaneous (hh A s h1 h2) (by simpa using hl)
    (show 0 < width (reserve P (T n)) from exp_pos _)
  refine ⟨ρ,hρ,fun u hu => (he u hu).trans ?_⟩
  rw [neg_mul]
  exact cost_rate hC hu hr (Nat.cast_nonneg _) (h3.trans (exp_le_exp.mpr hq))
    (err_pos P α T n) ha

end GraphClustering.Coupling
end
