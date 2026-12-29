module

public import LoadInflatedDirection
public import CubeCalibrate

/-! Lemma 13. A fixed inflation of the loading law and both empirical moments fits inside the subcritical margin. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.LoadingPath

open PairCount

variable {n p : ℕ} {u r A ν β x y : ℝ}

theorem strength_zero (r ν A : ℝ) :
    strength r ν A (1/3) 1 = ν^2 * (1 + r/(1-r*A)*(Cube.rStar^2)^2) := by
  have h₂ : second (1/3) = 1 := by norm_num [second]
  have h₁ : first (1/3) = Cube.rStar^2 := by rw [first,Cube.rStar]; ring
  rw [strength,mix,h₂,h₁,mul_one,one_mul]

theorem choose_inflation (hrA : r*A < 1)
    (hl : ν^2*(1 + r/(1-r*A)*(Cube.rStar^2)^2) < 1) :
    ∃ δ : ℝ, 0 < δ ∧ 1/3+δ < 1/2 ∧ r*(A+δ) < 1 ∧
      strength r ν (A+δ) (1/3+δ) (1+δ) < 1 := by
  have hd : 1-r*(A+0) ≠ 0 := by linarith
  have hc : ContinuousAt (fun δ => strength r ν (A+δ) (1/3+δ) (1+δ)) 0 := by
    unfold strength mix first second
    fun_prop (disch := assumption)
  have hc' : ContinuousAt (fun δ : ℝ => r*(A+δ)) 0 := by fun_prop
  have hq : strength r ν (A+0) (1/3+0) (1+0) < 1 := by
    simpa only [add_zero,strength_zero] using hl
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, 1/3 + δ < 1/2 :=
    ((show ContinuousAt (fun δ : ℝ => 1/3+δ) 0 by fun_prop).eventually
      (gt_mem_nhds (show (1:ℝ)/3 + 0 < 1/2 by norm_num))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,h₁,h₂,h₃,h₄⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (ht.and (((hc'.eventually (gt_mem_nhds (show r*(A+0) < 1 by linarith))).filter_mono
      nhdsWithin_le_nhds).and ((hc.eventually (gt_mem_nhds hq)).filter_mono
        nhdsWithin_le_nhds)))).exists
  exact ⟨δ,h₁,h₂,h₃,h₄⟩

theorem inflated_bound {r ν A : ℝ} (hr : 0 < r) (hv : 0 < ν) (_hA : 0 < A)
    (hrA : r*A < 1) (hl : ν^2*(1 + r/(1-r*A)*(Cube.rStar^2)^2) < 1) :
    ∃ u δ C : ℝ, 1/3 < u ∧ u < 1/2 ∧ 0 < δ ∧ 0 < C ∧ ∀ {n p : ℕ},
      0 < n → 0 < p → ∀ a : Fin n → ℝ, (∀ i, 0 ≤ a i) →
      (∑ i, a i) ≤ (1+δ)*n → (∑ i, a i^2) ≤ (A+δ)*n →
      ∀ w : Probe.E p, ‖w‖^2 ≤ (1+δ)*p →
      Integrable (fun v => signKernel a r u (Angular.coeff n ν ν w v)) (stdGaussian (Probe.E p)) ∧
      (∫ v, signKernel a r u (Angular.coeff n ν ν w v) ∂stdGaussian (Probe.E p)) ≤ C := by
  obtain ⟨δ,hδ,hu',hr',hq⟩ := choose_inflation hrA hl
  have hu : 1/3 < 1/3 + δ := by linarith
  refine ⟨1/3+δ,δ,2 * normFactor (r*(A+δ)) *
    normFactor (strength r ν (A+δ) (1/3+δ) (1+δ)),hu,hu',hδ,
    mul_pos (mul_pos zero_lt_two (normFactor_pos _)) (normFactor_pos _),?_⟩
  intro n p hn hp a ha ha₁ ha₂ w hw
  exact average_sign hn hp hr hv hr' ha ha₁ ha₂ hu.le hu'.le hw hq

end GraphClustering.LoadingPath
end
