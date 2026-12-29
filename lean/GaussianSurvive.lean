module

public import GaussianSurviveBranch
public import GaussianSurviveCompare
public import GaussianSurviveGrid

/-! Lemma 12(ii), Step 2. Only the cross-covariance bound on the retained
suffix is used. The common Gaussian takes variance `t j + max C₃ 0`, while
the two branches have independent starting offsets and increments. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering


open Real MeasureTheory ProbabilityTheory GaussianSurvive
open scoped NNReal ProbabilityTheory

universe u

/-- Simultaneous survival of two centered Gaussian paths from index `j`
through `J`, including the cases `j = 0` and negative thresholds. -/
theorem gaussian_survive (c C C₃ : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      (t : ℕ → ℝ≥0) (J j : ℕ) (y : ℝ) (X : Ω → Bool × Fin (J+1) → ℝ),
      t 0 = 0 → 0 < J → j ≤ J/2 →
      (∀ i < J, c ≤ (t (i+1):ℝ) - t i ∧ (t (i+1):ℝ) - t i ≤ C) →
      HasGaussianLaw X P → (∀ x, (∫ ω, X ω x ∂P) = 0) →
      (∀ b i k, cov[fun ω => X ω (b,i), fun ω => X ω (b,k); P] =
        (min (t i) (t k) : ℝ≥0)) →
      (∀ i k : Fin (J+1), j < i.val → j < k.val →
        cov[fun ω => X ω (true,i), fun ω => X ω (false,k); P] ≤ (t j:ℝ) + C₃) →
      P.real {ω | ∀ b (i : Fin (J+1)), j ≤ i.val → X ω (b,i) ≤ y} ≤
        K/J * exp (y + t j/2) := by
  let D := C₃.toNNReal
  obtain ⟨h,hh⟩ := exists_nat_gt ((D:ℝ)/c)
  have hh' : 0 < h := by
    exact_mod_cast (lt_of_le_of_lt (by positivity) hh : 0 < (h:ℝ))
  have hd : (D:ℝ) ≤ c*h := by rw [mul_comm]; exact ((div_lt_iff₀ hc).mp hh).le
  obtain ⟨K,hK,hb⟩ := sample_bound c C hc
  let L := 16*K^2 * exp (D/2 + C*h/4)
  refine ⟨max (4*h:ℝ) L,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro Ω m P t J j y X h0 hJ hj hgap hx hm hs hr
  let _ := hx.isProbabilityMeasure
  by_cases hlong : 4*h ≤ J
  · let n := J - (j+h)
    have hn : 0 < n := by unfold n; omega
    have hq : j+h+n ≤ J := by unfold n; omega
    have hv : BrownianBelow.Grid t J c C := ⟨hc,h0,hgap⟩
    obtain ⟨s,v,hv',hs',he⟩ := split_grid hv hq D hd
    let f := index (j+h) n J hq
    let g : Bool × Fin (n+1) → Bool × Fin (J+1) := fun x => (x.1,f x.2)
    have hf (i : Fin (n+1)) : j < (f i).val := by
      change j < j+h+i.val
      omega
    have hl := GaussianSurvive.compare (sample_law v n) (hb hn hv') s (t j + D)
      (reindex hx g) (fun x => hm (g x))
      (fun b i k => (hs b (f i) (f k)).trans (he i k))
      (fun i k => (hr _ _ (hf i) (hf k)).trans
        (add_le_add le_rfl (le_coe_toNNReal C₃))) y
    have hu : J ≤ 4*n := by unfold n; omega
    refine le_trans (measureReal_mono ?_) (hl.trans
      ((envelope_bound K y (t j) D s hJ hu hs').trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right _ L) (by positivity)) (exp_pos _).le)))
    intro ω hω x
    exact hω x.1 (f x.2) (hf _).le
  · let i : Fin (J+1) := ⟨j,by omega⟩
    have hl := marginal hx (true,i) (t j) (hm _) (by rw [hs,min_self]) y
    have hsmall : (J:ℝ) ≤ 4*h := by exact_mod_cast (show J ≤ 4*h by omega)
    have hu : 1 ≤ max (4*h:ℝ) L / J := (one_le_div (by positivity)).mpr
      (hsmall.trans (le_max_left _ _))
    refine le_trans (measureReal_mono ?_) (hl.trans
      (le_mul_of_one_le_left (exp_pos _).le hu))
    intro ω hω
    exact hω true i le_rfl

end GraphClustering
end
