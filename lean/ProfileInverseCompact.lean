module

public import Degree
public import ProfileInverseSmooth
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! Uniform inverse bounds for arbitrary normalizations in a fixed positive
interval. The compact domain allows both signs of the interaction. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Degree.ProfileRecovery

variable {ℓ : ℕ} {δ R τ τ₀ L U B : ℝ} {η : Param ℓ} {e : Triple ℓ} {z : ℝ}

def lower (ℓ : ℕ) (δ τ L : ℝ) : Source ℓ :=
  ((fun _ => δ, fun _ => δ), (0, 0, -τ), L)

def upper (ℓ : ℕ) (R τ U : ℝ) : Source ℓ :=
  ((1, fun _ => R), (fun _ => 4, fun _ => 2, τ), U)

/-- The normalization is an independent variable. Subcriticality is
needed for bounding the actual norm, and can be dropped here. -/
def domain (ℓ : ℕ) (δ R τ₀ τ L U : ℝ) : Set (Source ℓ) :=
  Set.Icc (lower ℓ δ τ L) (upper ℓ R τ U) ∩
  {x | (∑ i, x.1.1 i) = 1 ∧
    (∀ i j, i < j → x.1.2 i + δ ≤ x.1.2 j) ∧
    (∀ i, x.2.1.2.1 i ^ 2 ≤ x.2.1.1 i) ∧
    (∑ i, x.1.1 i * x.2.1.1 i) = 1 ∧
    1 / 8 ≤ (∑ i, x.1.1 i * x.2.1.2.1 i) ∧
    τ₀ ≤ |x.2.1.2.2|}

theorem mem_domain (hη : InBox δ R η) (he : Admissible η τ B e)
    (ht : τ₀ ≤ |e.2.2|) (hl : L ≤ z) (hu : z ≤ U) :
    (η,e,z) ∈ domain ℓ δ R τ₀ τ L U := by
  obtain ⟨htl,htu⟩ := abs_le.mp he.abs_le
  exact ⟨⟨⟨⟨hη.weight, hη.rate⟩, ⟨he.q_nonneg, he.r_nonneg, htl⟩, hl⟩,
    ⟨⟨hη.weight_le, hη.rate_le⟩, ⟨he.q_le, he.r_le, htu⟩, hu⟩⟩,
    hη.total, hη.gap, he.r_sq_le, he.total, he.avg_min, ht⟩

theorem domain_spec {x : Source ℓ} (hτ₀ : 0 < τ₀) (hL : 0 < L)
    (hx : x ∈ domain ℓ δ R τ₀ τ L U) :
    InBox δ R x.1 ∧ Admissible x.1 τ (cg x.1 * x.2.1.2.2 ^ 2) x.2.1 ∧
      x.2.1.2.2 ≠ 0 ∧ 0 < x.2.2 := by
  obtain ⟨⟨hl,hu⟩, hw, hg, hr, hq, ha, ht⟩ := hx
  exact ⟨⟨hl.1.1, hu.1.1, hw, hl.1.2, hu.1.2, hg⟩,
    ⟨hl.2.1.1, hu.2.1.1, hl.2.1.2.1, hu.2.1.2.1, hr, hq, ha,
      abs_le.mpr ⟨hl.2.1.2.2, hu.2.1.2.2⟩, le_rfl⟩,
    abs_pos.mp (hτ₀.trans_le ht), hL.trans_le hl.2.2⟩

theorem compact_domain (ℓ : ℕ) (δ R τ₀ τ L U : ℝ) :
    IsCompact (domain ℓ δ R τ₀ τ L U) := by
  unfold domain
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_and, Set.ofPred_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
  all_goals first | apply isClosed_eq | apply isClosed_le
  all_goals fun_prop

variable [NeZero ℓ]

private theorem continuous_encode {x : Source ℓ} (hδ : 0 < δ)
    (hη : InBox δ R x.1) (hz : 0 < x.2.2) : ContinuousAt encode x := by
  have hm := (mean_pos hδ hη).ne'
  have hp : ∀ k, mass x.1 k ≠ 0 := fun k => (mass_pos hδ hη k).ne'
  have hmass : ∀ k, ContinuousAt (fun y : Source ℓ => mass y.1 k) x := by
    intro k
    unfold mass phi
    simp only [div_eq_mul_inv]
    fun_prop
  have hmean : ContinuousAt (fun y : Source ℓ => mean y.1) x := by unfold mean; fun_prop
  have hcg : ContinuousAt (fun y : Source ℓ => cg y.1) x :=
    ContinuousAt.div (by fun_prop) hmean hm
  have hs : ∀ k, ContinuousAt (fun y : Source ℓ => sizeMass y.1 k) x := fun k =>
    ContinuousAt.div (continuousAt_const.mul (hmass k)) hmean hm
  have hpost : ∀ k i, ContinuousAt (fun y : Source ℓ => posterior y.1 k i) x := by
    intro k i
    unfold posterior phi
    refine ContinuousAt.div ?_ (hmass k) (hp k)
    simp only [div_eq_mul_inv]
    fun_prop
  unfold encode observe
  simp only [raw, avg]
  fun_prop (disch := exact hz.ne')

theorem uniform_inverse (hδ : 0 < δ) (hτ₀ : 0 < τ₀) (hL : 0 < L)
    (R τ U : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ domain ℓ δ R τ₀ τ L U, ∀ y ∈ domain ℓ δ R τ₀ τ L U,
      dist x.2.1 y.2.1 ≤ C * dist (encode x) (encode y) := by
  let s := domain ℓ δ R τ₀ τ L U
  have hc : IsCompact (encode '' s) := by
    apply (compact_domain ℓ δ R τ₀ τ L U).image_of_continuousOn
    intro x hx
    obtain ⟨hη, _, _, hz⟩ := domain_spec hτ₀ hL hx
    exact (continuous_encode hδ hη hz).continuousWithinAt
  have hloc : LocallyLipschitzOn (encode '' s) decode := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hη, he, ht, hz⟩ := domain_spec hτ₀ hL hx
    obtain ⟨K,t,hmem,hlip⟩ := (smooth_decode hδ hη he ht hz).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds hmem,hlip⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hloc
  refine ⟨K + 1, by positivity, ?_⟩
  have hrec : ∀ x ∈ s, decode (encode x) = x.2.1 := by
    intro x hx
    obtain ⟨hη, he, ht, hz⟩ := domain_spec hτ₀ hL hx
    exact decode_encode hδ hη he ht hz
  intro x hx y hy
  rw [← hrec x hx, ← hrec y hy]
  exact (hK.dist_le_mul _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

end GraphClustering.Degree.ProfileRecovery
end
