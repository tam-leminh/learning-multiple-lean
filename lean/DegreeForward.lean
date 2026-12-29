module

public import Degree
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Forward control of the first 2ℓ masses in the degree fit in Appendix N. -/

@[expose] public section

namespace GraphClustering.Degree

/-- The first 2ℓ masses are smooth in all the rates and weights. The
Lipschitz bound on the enclosing rectangle therefore holds throughout
the enlarged parameter set, including its boundary. -/
theorem first_lipschitz {ℓ : ℕ} [NeZero ℓ] {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ η η' : Param ℓ, InBox δ R η → InBox δ R η' →
      dist (first η) (first η') ≤ C * dist η η' := by
  have hdiff : ContDiff ℝ 1 (first (ℓ := ℓ)) := by
    refine contDiff_pi.mpr fun k => ?_
    unfold first mass phi
    simp only [div_eq_mul_inv]
    fun_prop
  let cap : Param ℓ := (1, fun _ => R)
  have hmem : ∀ η : Param ℓ, InBox δ R η → η ∈ Set.Icc 0 cap := by
    intro η hη
    exact ⟨⟨fun i => hδ.le.trans (hη.weight i), fun i => hδ.le.trans (hη.rate i)⟩,
      hη.weight_le, hη.rate_le⟩
  have hcompact : IsCompact (Set.Icc (0 : Param ℓ) cap) := isCompact_Icc
  obtain ⟨K, hK⟩ := hdiff.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hcompact
  have hp := hδ.trans_le hR
  refine ⟨K + R, add_pos_of_nonneg_of_pos K.coe_nonneg hp, fun η η' hη hη' => ?_⟩
  exact (hK.dist_le_mul η (hmem η hη) η' (hmem η' hη')).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp.le) dist_nonneg)

end GraphClustering.Degree
