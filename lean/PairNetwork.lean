module

public import PairExperiment

/-! Proposition 3. The pre-feature law is the finite graph and posterior experiment
with conditionally independent loadings. All remaining estimates in the common-degree
branch concern the path matrix and the explicit remainder of the pair expansion. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open GraphClustering.Cycle GraphClustering.Degree

namespace GraphClustering.PairTest

variable {n ℓ : ℕ}

def network (n p : ℕ) (η : Param ℓ) (τ ν : ℝ) (b : Fin ℓ → Measure ℝ) :
    Measure (Observation n p ℓ) :=
  (((vertexLaw n η τ b).prod (noise (Fin p))).prod (noise (Fin n × Fin p))).map
    (observeNetwork ν)

theorem direction_limit {p : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, c * n ≤ (p n : ℝ)) :
    Tendsto (fun n => 2 / ((p n:ℝ) * (tolerance n)^2)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.const_div_atTop 2) (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [hp, eventually_gt_atTop 0] with n hpn hn
  have hn' : 0 < (n:ℝ) := by positivity
  apply div_le_div_of_nonneg_left (by norm_num) (by change 0 < c * (n:ℝ)^((1:ℝ)/3); positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hpn (sq_nonneg (tolerance n)))
  change c * (n:ℝ)^((1:ℝ)/3) ≤ _
  rw [mul_assoc, tolerance, ← Real.rpow_mul_natCast hn'.le]
  have he : (n:ℝ) * (n:ℝ)^((-(1:ℝ)/3) * (2:ℕ)) = (n:ℝ)^((1:ℝ)/3) := by
    rw [mul_comm, ← Real.rpow_add_one hn'.ne']
    congr 1
    norm_num
  exact le_of_eq (congrArg (c * ·) he.symm)

def TestBounds (p L : ℕ → ℕ) (η : Param ℓ) (e : Triple ℓ) (τ ν r K C : ℝ)
    (b : Fin ℓ → Measure ℝ) : Prop :=
  ∃ G : ∀ n, Set (Vertex n ℓ),
    Tendsto (fun n => (vertexLaw n η τ b).real (G n)ᶜ) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, MeasurableSet (G n) ∧ PathBounds η e (L n) ν r K (G n) ∧
      RemainderBound (p n) η e (L n) ν C (G n)

variable [NeZero ℓ] {δ R τ ν r K C c : ℝ} {η : Param ℓ} {e : Triple ℓ}
    {p L : ℕ → ℕ} {b : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (b i)]

private theorem network_error (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hν : 0 ≤ ν) (hr : |r| ≤ 1)
    (hc : 0 < c) (hp : ∀ᶠ n in atTop, c * n ≤ (p n : ℝ)) (hC : 0 ≤ C)
    (h : TestBounds p L η e τ ν r K C b)
    (E : ∀ n, Set (Observation n (p n) ℓ)) (hE : ∀ n, MeasurableSet (E n))
    (hsep : ∀ᶠ n in atTop, ∀ s : ℝ, |s-r| ≤ (2*K+1) * tolerance n →
      ∀ o ∈ E n, o ∈ (pathRule n (p n) η e (L n)).normalized →
      testTime n / 3 ≤ |(pathRule n (p n) η e (L n)).score o - scoreMean n s|) :
    Tendsto (fun n => (network n (p n) η τ ν b).real (E n)) atTop (𝓝 0) := by
  obtain ⟨G, hlim, hgood⟩ := h
  have hlim' := hlim.add (direction_limit hc hp)
  rw [add_zero] at hlim'
  apply error_tendsto_zero (C:=1+C) (fun _ => measureReal_nonneg) hlim'
  filter_upwards [hp, hgood, hsep, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*R^2/δ)),
    testTime_tendsto.eventually (eventually_ge_atTop 1)]
    with n hpn hg hs hn hsize htime
  have hp' : 0 < p n := by exact_mod_cast (lt_of_lt_of_le (by positivity) hpn : (0:ℝ) < p n)
  have : IsProbabilityMeasure (vertexLaw n η τ b) := vertexLaw_prob hδ hη ht hsize
  let P := experiment (p n) (vertexLaw n η τ b) ν (G n) hg.1
  let U := pathRule n (p n) η e (L n)
  have hm : P.Moments U n r (2*K+1) (1+C) :=
    (experiment_pairings hn hp' _ hg.1 hν hr hg.2.1 hg.2.2).cycles.moments
  refine le_trans ?_ (add_le_add_left (experiment_failure hn hp' (vertexLaw n η τ b)
    ν (G n) hg.1) _)
  apply P.error_bound U htime (by positivity) (hE n)
  intro i hi
  obtain ⟨hok,s,hsig,hlp,hmean,hvar⟩ := hm i hi
  refine ⟨hlp,hvar,fun z hz => ?_⟩
  rw [hmean]
  exact hs s hsig _ hz (hok z)

/-- Common degree parameter. Both error limits now concern the same observable
test with the actual path matrix. The inputs TestBounds are needed only for
the first candidate and involve no unknown feature noise. -/
theorem consistent_network {B ν' : ℝ} {e' : Triple ℓ}
    {b' : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (b' i)]
    (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1) (hB : B < 1)
    (he : Admissible η τ B e) (he' : Admissible η τ B e')
    (hdiff : Degree.covariance η e ≠ Degree.covariance η e')
    (hν : 0 ≤ ν) (hν' : 0 ≤ ν')
    (hc : 0 < c) (hp : ∀ᶠ n in atTop, c * n ≤ (p n : ℝ))
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (h₁ : TestBounds p L η e e.2.2 ν 1 K C b)
    (h₂ : TestBounds p L η e e'.2.2 ν'
      (∑' i, profile η e' i * profile η e i) K C b') :
    Tendsto (fun n => (network n (p n) η e.2.2 ν b).real
      ((pathRule n (p n) η e (L n)).accept n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n => (network n (p n) η e'.2.2 ν' b').real
      ((pathRule n (p n) η e (L n)).accept n)) atTop (𝓝 0) := by
  have hr := profile_overlap_strict hδ hη hτ hB he' he hdiff.symm
  have hs := score_separation hr.1.le hr.2 (show 0 < 2*K+1 by positivity)
  let U := fun n => pathRule n (p n) η e (L n)
  constructor
  · refine network_error hδ hη (he.abs_le.trans hτ.le) hν (by simp) hc hp hC h₁
      (fun n => ((U n).accept n)ᶜ) (fun n => ((U n).measurable_accept n).compl) ?_
    filter_upwards [hs] with n hsep
    intro s hsig o herr hok
    have hlow : (U n).score o ≤ testTime n / 2 :=
      le_of_not_gt fun hgt => herr ⟨hok, hgt⟩
    change testTime n / 3 ≤ |(U n).score o - scoreMean n s|
    exact le_trans (by linarith only [(hsep s).1 hsig, hlow]) (neg_le_abs _)
  · refine network_error hδ hη (he'.abs_le.trans hτ.le) hν'
      ((abs_of_pos hr.1).le.trans hr.2.le) hc hp hC h₂
      (fun n => (U n).accept n) (fun n => (U n).measurable_accept n) ?_
    filter_upwards [hs] with n hsep
    intro s hsig o herr _
    have hhigh : testTime n / 2 < (U n).score o := herr.2
    change testTime n / 3 ≤ |(U n).score o - scoreMean n s|
    exact le_trans (by linarith only [(hsep s).2 hsig, hhigh]) (le_abs_self _)

end GraphClustering.PairTest
end
