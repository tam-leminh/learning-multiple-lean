module

public import NetCount

/-! Uniform bounds for mass, root moment, covariance and graph strength on the parameter box. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


def massQ (η : Param ℓ) (e : Triple ℓ) := ∑ i, η.1 i * e.1 i

def statistics (x : Param ℓ × Triple ℓ) :=
  (massQ x.1 x.2,root x.1 x.2,Degree.covariance x.1 x.2,cg x.1 * x.2.2.2^2)

structure Controls (η ξ : Param ℓ) (e f : Triple ℓ) (a : ℝ) : Prop where
  mass : |massQ η e - massQ ξ f| ≤ a
  rootDiff : |root η e - root ξ f| ≤ a
  target : |Degree.covariance η e - Degree.covariance ξ f| ≤ a
  level : |cg η * e.2.2^2 - cg ξ * f.2.2^2| ≤ a

def Stable (ℓ : ℕ) (δ R U : ℝ) : Prop :=
  ∀ η ξ : Param ℓ, ∀ e f : Triple ℓ, InBox δ R η → InBox δ R ξ →
    dist e 0 ≤ 4 → dist f 0 ≤ 4 → Controls η ξ e f (U * dist (η,e) (ξ,f))

theorem stable (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) :
    ∃ U : ℝ, 1 ≤ U ∧ Stable ℓ δ R U := by
  let S := box ℓ δ R ×ˢ Metric.closedBall (0 : Triple ℓ) 4
  have hc : IsCompact S := (compact_box ℓ δ R).prod (isCompact_closedBall _ _)
  have hloc : LocallyLipschitzOn S statistics := by
    intro x hx
    have hm : mean x.1 ≠ 0 := (mean_pos hδ (R := R) hx.1).ne'
    have hd : ContDiffAt ℝ 1 statistics x := by
      unfold statistics massQ root Degree.covariance cg
      have hh : ContDiff ℝ 1 (mean (ℓ := ℓ)) := by unfold mean; fun_prop
      fun_prop (disch := exact hm)
    obtain ⟨K,t,ht,hk⟩ := hd.exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hk⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hloc
  refine ⟨K+1,le_add_of_nonneg_left K.coe_nonneg,?_⟩
  intro η ξ e f hη hξ he hf
  have hh := (hK.dist_le_mul (η,e) ⟨hη,he⟩ (ξ,f) ⟨hξ,hf⟩).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  simp only [statistics,Prod.dist_eq,max_le_iff,Real.dist_eq] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2⟩

def difference (x y : Coord → ℝ) := √(∑' i, (x i - y i)^2)

def gap (η : Param ℓ) (e : Triple ℓ) (ξ : Param ℓ) (f : Triple ℓ) :=
  difference (profile η e) (profile ξ f)

def Geometry (ℓ : ℕ) (δ R τ₀ τ B V : ℝ) : Prop :=
  ∀ η ξ : Param ℓ, ∀ e f : Triple ℓ, InBox δ R η → InBox δ R ξ →
    Valid η τ₀ τ B e → Valid ξ τ₀ τ B f →
      gap η e ξ f ≤ V * dist (η,e) (ξ,f) ∧
      dist (η,e) (ξ,f) ≤ V * (dist η ξ + gap η e ξ f)

theorem geometry (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) (ht : 0 < τ₀)
    (ht' : τ₀ ≤ τ) (hτ : τ < 1) (hB : B < 1) :
    ∃ V : ℝ, 1 ≤ V ∧ Geometry ℓ δ R τ₀ τ B V := by
  obtain ⟨C,hC,h⟩ := (profile_geometry (ℓ := ℓ) hδ hR ht ht' hτ hB).1
  refine ⟨C+1,le_add_of_nonneg_left hC.le,?_⟩
  intro η ξ e f hη hξ he hf
  obtain ⟨ha,hb⟩ := h η ξ e f hη hξ he.toAdmissible hf.toAdmissible he.low hf.low
  have h0 : 0 ≤ gap η e ξ f := sqrt_nonneg _
  have hc : C ≤ C+1 := le_add_of_nonneg_right zero_le_one
  refine ⟨((le_max_right _ _).trans ha).trans (mul_le_mul_of_nonneg_right hc dist_nonneg),
    hb.trans ?_⟩
  exact mul_le_mul hc (max_le (le_add_of_nonneg_right h0) (le_add_of_nonneg_left dist_nonneg))
    (le_max_of_le_left dist_nonneg) (by positivity)

theorem Valid.bounded (hδ : 0 < δ) (hη : InBox δ R η) (he : Valid η τ₀ τ B e) :
    |Degree.covariance η e| ≤ 3 := by
  let z := ∑ i, η.1 i * η.2 i * e.1 i
  have hz : 0 ≤ z := sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (hδ.le.trans (hη.weight i)) (hδ.le.trans (hη.rate i))) (he.q_nonneg i)
  have ht : z ≤ mean η * 4 := by
    rw [mean,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he.q_le i)
      (mul_nonneg (hδ.le.trans (hη.weight i)) (hδ.le.trans (hη.rate i)))
  have hm := mean_pos hδ hη
  have hu : z / mean η ≤ 4 := (div_le_iff₀ hm).mpr (by rwa [mul_comm])
  change |z / mean η - 1| ≤ 3
  rw [abs_le]
  constructor <;> linarith [div_nonneg hz hm.le]

omit [NeZero ℓ] in
theorem target_error (hU : 1 ≤ U) (hu : Stable ℓ δ R U)
    (hv : Geometry ℓ δ R τ₀ τ B V) (ht : τ < 1)
    (hη : InBox δ R η) (hξ : InBox δ R ξ)
    (he : Valid η τ₀ τ B e) (hf : Valid ξ τ₀ τ B f) :
    |Degree.covariance η e - Degree.covariance ξ f| ≤ U*V * (dist η ξ + gap η e ξ f) := by
  have hh := (hu _ _ _ _ hη hξ (he.dist_zero ht) (hf.dist_zero ht)).target
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (hv _ _ _ _ hη hξ he hf).2
    (zero_le_one.trans hU))

end GraphClustering.CandidateNet
end
