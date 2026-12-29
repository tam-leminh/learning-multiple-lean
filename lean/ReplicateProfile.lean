module

public import ReplicateStrength
public import ReplicateGraphPair

/-! Eligibility of the true candidate and the distance identity for two graph laws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {ℓ : ℕ} {δ T K H C d ε : ℝ} {P Q : Population ℓ}
variable {U V A : Set (Vertex n ℓ)} {hU : MeasurableSet U} {hV : MeasurableSet V}
variable {B₁ B₂ D c b : ℝ} {o : Visible n ℓ} {v : Hidden n p ℓ} [NeZero ℓ]

def profileVector (P : Population ℓ) := Path.vector P.η (Path.fromTriple P.η P.triple)
def profileBound (δ T : ℝ) := √(16+T*16/(1-(1-δ)))

theorem profile_norm (h : Range P δ T) :
    ‖profileVector P‖ = √P.Phi := by
  obtain ⟨d,hd,hP⟩ := h.box
  have ht := sub_lt_self (1:ℝ) h.pos
  rw [profileVector,Path.vector_triple hd hP ht h.admissible,Path.lift_norm]
  change rawNorm P.η P.triple = _
  rw [rawNorm_eq hd hP ht h.admissible,P.raw_product]

theorem profile_lower (h : Range P δ T) : 1 ≤ ‖profileVector P‖ := by
  rw [profile_norm h]
  exact Real.one_le_sqrt.mpr h.phi_one.le

theorem graph_amp (h : Range P δ T) (hl : 1/2 ≤ level P)
    (hb : 4 ≤ b) (hb' : 8*profileBound δ T ≤ b) : b⁻¹ ≤ √P.ν/2 := by
  obtain ⟨d,hd,hP⟩ := h.box
  have ht := sub_lt_self (1:ℝ) h.pos
  obtain ⟨_,hu,_,he⟩ := Path.Basis.generating_calibration P hd hP ht h.tau_hi ht h.graph h.signal
  refine amp_lower (by linarith) hb' ?_ P.strength (by nlinarith [h.strength_sq])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu P.strength.le)
  rw [he]
  exact Real.le_sqrt_of_sq_le (by unfold level at hl; linarith)

theorem graph_eligible (h : Range P δ T) (hb : P.B ≤ B₁) :
    Path.Basis.Eligible P.η P.η B₁ 4 (1/2) (Path.fromTriple P.η P.triple) := by
  obtain ⟨d,hd,hP⟩ := h.box
  have he := Path.fromTriple_controlled hd hP
    (sub_le_self 1 h.pos.le) (le_refl 4) h.admissible
  refine ⟨⟨he.g_le,he.h_le,he.t_le⟩,?_,?_⟩
  · rw [show (2:ℝ)*(1/2) = 1 by norm_num]
    exact profile_lower h
  · rw [min_self]
    exact P.graph_level.trans_le hb

theorem profile_eval (h : Range P δ T) (i : Degree.Coord) :
    Path.profile (profileVector P) i = Degree.profile P.η P.triple i := by
  obtain ⟨d,hd,hP⟩ := h.box
  rw [profileVector,Path.vector_triple hd hP (sub_lt_self _ h.pos) h.admissible,Path.profile_lift]

theorem profile_unit (h : Range P δ T) : ‖Path.profile (profileVector P)‖ = 1 :=
  Path.profile_unit _ (zero_lt_one.trans_le (profile_lower h))

theorem profile_gap (h : Partners P Q δ T) :
    gap P Q = ‖Path.profile (profileVector P) - Path.profile (profileVector Q)‖ := by
  rw [gap,profileDistance,show dist P.η Q.η = 0 by rw [h.same,dist_self],
    max_eq_right (Real.sqrt_nonneg _)]
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,lp.inner_eq_tsum]
  congr 1
  exact tsum_congr fun i => by simp [profile_eval h.left,profile_eval h.right,sq]

theorem profile_dot (h : Partners P Q δ T) :
    ⟪Path.profile (profileVector Q),Path.profile (profileVector P)⟫ = 1 - gap P Q ^ 2 / 2 := by
  rw [real_inner_comm,profile_gap h,norm_sub_sq_real,profile_unit h.left,profile_unit h.right]
  ring

theorem graph_target (h : Partners P Q δ T) : |√(level P) * (1-gap P Q^2/2)| ≤ 2 := by
  rw [← profile_dot h,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hu := abs_real_inner_le_norm (Path.profile (profileVector Q)) (Path.profile (profileVector P))
  rw [profile_unit h.right,profile_unit h.left,one_mul] at hu
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hu).trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [h.left.signal]⟩)


end GraphClustering.Replicate
end
