module

public import MatrixGeoNecessary

/-! An explicit balanced sequence witnessing the sample-count lower bound. Even consistency
at every interior parameter on this one sequence is impossible. -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory GraphClustering.Three GraphClustering.Inference GraphClustering.Replicate
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixGeo

def balancedRows (k : ℕ) : Rows (3 * k) where
  loc i := (finProdFinEquiv.symm i).1
  balanced j := by
    have he : #{i : Fin (3 * k) | (finProdFinEquiv.symm i).1 = j} = k := by
      rw [card_filter]
      rw [← finProdFinEquiv.sum_comp]
      rw [Fintype.sum_prod_type]
      simp
    exact congrArg (3 * ·) he

theorem square_sizes : Tendsto (fun k : ℕ => 3 * k) atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono fun k hk => by omega

theorem square_side : ∀ᶠ k : ℕ in atTop, Probe.Side (3 * k) (3 * k) 1 := by
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact ⟨by omega, by omega, by simp, by simp⟩

/-- This statement quantifies over estimator families that may use the supplied
strength. In the unknown-strength case the estimator has no strength input. -/
def ConsistentOnSquares (known : Bool) (m : ℕ) : Prop :=
  ∃ f : Option ℝ → ∀ k : ℕ, Estimator (View Unit m (3 * k) (3 * k)),
    ∀ a : Law, (∀ i, 0 < a.q i ∧ a.q i < 2) → ∀ e : ℝ, 0 < e →
      Tendsto (fun k => chance (fun y => groupView (balancedRows k) y m (3 * k))
        Law.target e (f (if known then some a.ν else none) k) a) atTop (𝓝 1)

theorem count_necessary {known : Bool} {m : ℕ} (h : ConsistentOnSquares known m) :
    2 * dimension known ≤ m := by
  obtain ⟨f, hf⟩ := h
  by_contra! hm
  let u := if known then some arcStrength else none
  obtain ⟨a, ha, hi, e, he, ht⟩ :=
    proposition6_lower hm le_rfl square_sizes square_side balancedRows (f u)
  have hv : (if known then some a.ν else none) = u := by
    unfold u
    split
    next h => rw [ha h]
    next => rfl
  apply ht
  have hh := hf a hi e he
  rwa [hv] at hh

theorem known_count_necessary {m : ℕ} (h : ConsistentOnSquares true m) : 2 ≤ m :=
  count_necessary h

theorem unknown_count_necessary {m : ℕ} (h : ConsistentOnSquares false m) : 4 ≤ m :=
  count_necessary h

end GraphClustering.MatrixGeo
end
