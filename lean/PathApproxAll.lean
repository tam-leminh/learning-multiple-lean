module

public import Lemma18
public import PathApproxStable
public import PathApproxProfiles
public import PathColorLaw
public import ReplicateGraphForms

/-! The four path estimates with one common table of bits for the entire candidate class. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real Matrix
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.Path GraphClustering.Path.Basis GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Path.Approx

variable {ℓ n : ℕ}

/-- The estimates for the actual output matrix. The same bits are used for
both candidates and for all calls on this graph. -/
def Bounds {k : ℕ} (P : Population ℓ) (θ : Graph n → Param ℓ)
    (B₁ B₂ G d D c : ℝ) (v : Vertex n ℓ) (z : GraphRandom.Code n B₂ k) : Prop :=
  let ξ := θ v.1.2.1
  let K := fun a => Approx.raw (fromGraph ξ v.1.2.1 v.1.2.2) (Color.bitDraws z) a
  let H := fun a => normalized (K a)
  let X := vertexSignal v.1.1 v.2
  let T := Path.profile (vector P.η (fromTriple P.η P.triple))
  let F := fun a => Path.profile (vector ξ a)
  let r := c * Path.scale n
  let d' := min d (G/2)
  ∀ e f : Candidate, Eligible P.η ξ B₁ G d e → Eligible P.η ξ B₁ G d f →
    0 < Z (K e) ∧ |Z (K e) - ‖vector ξ e‖ ^ 2| ≤ r + Path.scale n ∧
    |P.ν * form (H e) X - √(P.ν^2 * P.Phi) * ⟪T, F e⟫| ≤ signalFactor D d' * r + Path.scale n ∧
    |innerTrace (H e) (H f) - ⟪F e, F f⟫| ≤ traceFactor d' * r + Path.scale n ∧
    length (H e *ᵥ X) + length ((H e)^2 *ᵥ X) + ((H e)^4).trace / n ≤ momentCap D d' + 3

private theorem square_bounds {d t K y a : ℝ} (hd : 0 < d) (hK : 2 ≤ K)
    (ht : 2*d ≤ t) (ht' : t ≤ K) (hy : |y - t^2| ≤ a) (ha : a ≤ min (d^2) 1) :
    d ≤ √y ∧ √y ≤ K + 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp ha
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 2*d) (by linarith : 0 ≤ t) |>.mpr ht]
  · apply (Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩)
    nlinarith [sq_le_sq₀ (by linarith : 0 ≤ t) (by linarith : 0 ≤ K) |>.mpr ht']

private theorem signal_stable {δ K : ℝ} {A B : Mat n} {x : Probe.E n}
    {P : Population ℓ} (hδ : 0 < δ) (hK : 2 ≤ K) (hν : P.ν ≤ K)
    (hx : ‖x‖ ≤ 2) (h : Near A B (Approx.tolerance n δ)) (hs : Small n δ K) :
    |P.ν * form B x.ofLp - P.ν * form A x.ofLp| ≤ Path.scale n := by
  have hl : length x.ofLp ≤ K := (norm_dot x).le.trans (hx.trans hK)
  have ht : 0 ≤ Approx.tolerance n δ := by unfold tolerance; positivity
  have hK' : 0 ≤ K := by linarith
  rw [← mul_sub,abs_mul,abs_of_pos P.strength]
  calc
    _ ≤ K * (K * (Approx.tolerance n δ * K)) :=
      mul_le_mul hν (h.form hl) (abs_nonneg _) hK'
    _ = Approx.tolerance n δ * K^3 := by ring
    _ ≤ Approx.tolerance n δ * K^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide)) ht
    _ ≤ _ := hs.signal

private theorem add_error {x y z a b : ℝ}
    (h : |x-y| ≤ a) (h' : |y-z| ≤ b) : |x-z| ≤ b + a :=
  (abs_sub_le x y z).trans ((add_le_add h h').trans_eq (add_comm _ _))

/-- Transfer on the event where the walk expansion and the coloring
approximation both hold. No enumeration of the degree functions is needed. -/
theorem bounds_eventually {d G K : ℝ} (hd : 0 < d) (hG : 0 < G) (hK : 2 ≤ K)
    (B₁ B₂ D c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {P : Population ℓ} {θ : Graph n → Param ℓ}
      {v : Vertex n ℓ} {z : GraphRandom.Code n B₂ k},
      v ∈ walkSuccess P θ B₁ B₂ G d D c →
      Accurate (fromGraph (θ v.1.2.1) v.1.2.1 v.1.2.2) (Color.bitDraws z) →
      (∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) → P.ν ≤ K →
      (∀ e, Eligible P.η (θ v.1.2.1) B₁ G d e → ‖vector (θ v.1.2.1) e‖ ≤ K) →
      Bounds P θ B₁ B₂ G d D c v z := by
  have ht : Tendsto (fun n => c * Path.scale n) atTop (𝓝 0) := by
    simpa using Path.scale_tendsto_zero.const_mul c
  have hδ : 0 < d/(G^2 + 1) := by positivity
  filter_upwards [stable hd hG (show 2 ≤ K + 1 by linarith), small_eventually hδ K,
    ht.eventually (ge_mem_nhds (show 0 < min (d^2) 1 by positivity)),
    eventually_gt_atTop 0] with n hstab hs hsmall hn
  intro k P θ v z hv ha hz hν hnorm
  let ξ := θ v.1.2.1
  let F := fromGraph ξ v.1.2.1 v.1.2.2
  let A := fun e => Path.raw F (walkCutoff n B₂) e
  let B := fun e => Approx.raw F (Color.bitDraws z) e
  have hu (e : Candidate) (he : Eligible P.η ξ B₁ G d e) :
      0 < Z (B e) ∧ |Z (B e) - Z (A e)| ≤ Path.scale n ∧
      Near (normalized (A e)) (normalized (B e)) (Approx.tolerance n (d/(G^2+1))) := by
    have he' := (lemma18_bounds hv he he).2.1
    have hl := square_bounds hd hK he.2.1 (hnorm e he) he' hsmall
    exact hstab ha he.1 hl.1 hl.2
  intro e f he hf
  obtain ⟨hpos, hZ, he'⟩ := hu e he
  obtain ⟨_, h₁, h₂, h₃, h₄⟩ := lemma18_bounds hv he hf
  have hx := graphX_norm hn v.1.1 hz
  have hsig := signal_stable hδ hK hν hx he' hs
  have hm := moments_stable he' hs _ hx
  rw [graphX_eq] at hsig hm
  exact ⟨hpos, add_error hZ h₁, add_error hsig h₂,
    add_error ((he'.mixed (hu f hf).2.2 hs.size).trans hs.mixed) h₃,
    hm.trans (add_le_add_left h₄ _)⟩

end GraphClustering.Path.Approx
end
