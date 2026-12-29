module

public import LikelihoodKernel
public import PropOneNullOverlap

/-! A comparison population with unit loadings, keeping all graph and sign parameters. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


def unitLaw (P : Population ℓ) : Population ℓ :=
  { P with
    b := fun _ => Measure.dirac 1
    prob := fun _ => inferInstance
    support := fun _ => by norm_num
    mean_b := by simpa only [integral_dirac,mul_one] using P.total }

def flat (P : Population ℓ) : Population ℓ :=
  { unitLaw P with
    ν := (1 + |(unitLaw P).Phi|)⁻¹
    strength := by positivity }

theorem range_flat (h : Range P δ T) : Range (flat P) δ T := by
  refine ⟨h.pos,h.small,h.big,h.degree_lo,h.degree_hi,h.lower,h.upper,h.tau_lo,h.tau_hi,
    h.graph,?_⟩
  change (1 + |(unitLaw P).Phi|)⁻¹ ^ 2 * (unitLaw P).Phi ≤ 2
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (unitLaw P).Phi,le_abs_self (unitLaw P).Phi]

private theorem constant_moment [NeZero ℓ] (h : Range P δ T) (k : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) (ho : f 1 = 1) : ∫ y, f y ∂Pressure.given (flat P) k = 1 := by
  obtain ⟨d,hd,hP⟩ := (range_flat h).box
  rw [Pressure.integral_given hd hP k hf]
  change ∑ i, posterior (flat P).η k i * ∫ y, f (√y) ∂Measure.dirac 1 = _
  simpa only [integral_dirac,sqrt_one,ho,mul_one] using posterior_sum hd hP k

theorem window_flat [NeZero ℓ] (h : Range P δ T) {d : Fin n → ℕ} {R L : ℝ}
    (hw : window P d δ R K L x z) :
    window (flat P) d δ R K L x 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,⟨hs,hx⟩⟩ := hw
  have he : 0 ≤ 9*(K*√n) := by simpa only [sum_empty] using hs.count ∅
  have ho : Pressure.Close d (fun _ => 0) (fun _ => 0) (9*(K*√n)) := by
    intro s
    simpa [Pressure.slice] using he
  refine ⟨h₁,h₂,h₃,h₄,⟨?_,hs.count,?_,?_,?_⟩,hx⟩
  · intro i
    simp [Pressure.root,Real.one_le_sqrt]
  · have hf (k : ℕ) : Pressure.first (Pressure.given (flat P) k) = 1 :=
      constant_moment h k (f := fun y => y) continuous_id rfl
    simpa only [Pressure.root,Pi.one_apply,sqrt_one,hf,sub_self] using ho
  · have hf (k : ℕ) : Pressure.second (Pressure.given (flat P) k) = 1 :=
      constant_moment h k (f := fun y => y^2) (by fun_prop) (one_pow _)
    simpa only [Pressure.root,Pi.one_apply,sqrt_one,hf,one_pow,sub_self] using ho
  · have hf (k : ℕ) : Pressure.fourth (Pressure.given (flat P) k) = 1 :=
      constant_moment h k (f := fun y => y^4) (by fun_prop) (one_pow _)
    simpa only [Pressure.root,Pi.one_apply,sqrt_one,hf,one_pow,sub_self] using ho

private theorem loading_flat_ae (P : Population ℓ) (x : Draw n ℓ) :
    ∀ᵐ z ∂loadingLaw (flat P).b x, z = 1 := by
  have ha : ∀ᵐ z ∂loadingLaw (flat P).b x, ∀ i, z i = 1 := by
    rw [ae_all_iff]
    intro i
    have h : ∀ᵐ a ∂(flat P).b (x i).1, a = 1 := by
      change ∀ᵐ a ∂Measure.dirac (1:ℝ), a = 1
      simp
    exact (Measure.tendsto_eval_ae_ae (μ := fun j => (flat P).b (x j).1) (i := i)).eventually h
  exact ha.mono fun _ hz => funext hz

private theorem post_flat (P : Population ℓ) (d : Fin n → ℕ) (F : LocalTest n ℓ) :
    Pressure.postMean (flat P) d F =
      ∑ x, ENNReal.ofReal (Pressure.postWeight P.η d x) * F x 1 := by
  refine sum_congr rfl fun x _ => congrArg (fun c => ENNReal.ofReal
    (Pressure.postWeight P.η d x) * c) ?_
  rw [lintegral_congr_ae ((loading_flat_ae P x).mono fun _ hz => congrArg (F x) hz)]
  simp

private theorem post_flat_le (P : Population ℓ) (d : Fin n → ℕ) (F G H : LocalTest n ℓ)
    (hf : ∀ x z, F x z ≤ G x 1 + H x 1) :
    Pressure.postMean P d F ≤ Pressure.postMean (flat P) d G + Pressure.postMean (flat P) d H := by
  rw [post_flat,post_flat,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  exact mul_le_mul_right ((lintegral_mono (hf x)).trans_eq (by simp)) _

theorem joint_flat_le (P : Population ℓ) (F G H : GraphTest n ℓ)
    (hf : ∀ g a x z j t, F g a x z j t ≤ G g a x 1 j 1 + H g a x 1 j 1) :
    jointMean P P F ≤ jointMean (flat P) (flat P) G + jointMean (flat P) (flat P) H := by
  unfold jointMean graphMean
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun a _ => ?_) _
  rw [← mul_add]
  exact mul_le_mul_right (post_flat_le P (degree g) _ _ _ fun x z =>
    post_flat_le P (degree g) _ _ _ (hf g a x z)) _

end GraphClustering.Recovery
end

