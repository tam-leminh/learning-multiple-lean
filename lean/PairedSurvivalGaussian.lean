module

public import PairedSurvivalTrace
public import GaussianSurviveIncrements

/-! The comparison law on two paths uses one common Gaussian source.
Direct covariance calculation gives the required bound without conditioning
on the prefixes. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.Replicate.Paired

open Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
  GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical ProbabilityTheory

variable {m n p J j M : ℕ} {A : Bool → Fin m → Op n} {x : Bool → Fin m → Spike n p}
  {B C d a b L K T : ℝ}


def low {Ω : Type} (G : Ω → Slot J → ℝ) (j : ℕ) (y : ℝ) : Set Ω :=
  {ω | ∀ b (i : Fin (J+1)), j ≤ i.val → G ω (b,i) ≤ y}

theorem low_meas {Ω : Type} [MeasurableSpace Ω] {G : Ω → Slot J → ℝ}
    (h : Measurable G) (j : ℕ) (y : ℝ) : MeasurableSet (low G j y) := by
  simp only [low,Set.ofPred_forall]
  exact .iInter fun _ => .iInter fun _ => .iInter fun _ =>
    measurableSet_le ((measurable_pi_apply _).comp h) measurable_const

def GaussianBound (m : ℕ) (d K : ℝ) :=
  ∀ {n p J j : ℕ} [NeZero n] {A : Bool → Fin m → Op n}
    (h : ∀ b r, Sym (A b r)) (x : Bool → Fin m → Spike n p),
    0 < J → j ≤ J/2 → (∀ b r, tr ((A b r)^2) = n) → Separated A j d → ∀ y : ℝ,
    (Cycle.noise (ShortGaussian.Source m n (4^J))).real
      (low (GaussianPath.compare (4^J) (array J h x)) j y) ≤
      K / J * exp (y + cycleTime m j/2)

theorem gaussian_bound (hm : 0 < m) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ GaussianBound m d K := by
  obtain ⟨K,hK,hG⟩ := gaussian_survive.{0} (m/4) (2*m) (m*(1/(2*d))) (by positivity)
  refine ⟨K,hK,?_⟩
  intro n p J j hn A h x hJ hj ht hs y
  have h0 : time m 0 = 0 := by ext; simp [time,cycleTime]; rfl
  refine hG (time m) J j y _ h0 hJ hj (fun i _ => ShortGaussian.time_step m i)
    (ShortGaussian.compare_law _ _) ?_ (same_cov h x ht) (cross_cov h x hd hs)
  intro i
  simp only [ShortGaussian.compare_eq]
  exact mean_linear_noise _

end GraphClustering.Replicate.Paired
end
