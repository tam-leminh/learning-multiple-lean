module

public import PairedSurvivalScale

/-! Lemma 12(ii), Step 2, in the notation of the replicated likelihood.
The constant is uniform in the retained draws, the matrices, the two tests'
parameters, and the early separation scale. The error term includes the
single simultaneous comparison for both residual paths. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.Replicate


open Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal Classical

variable {m n p j : ℕ} {B B' d E K T b a Δ e : ℝ}

/-- The conditional estimate on the simultaneous success of two restrictions.
The price is `K/T * exp (b - a*j^(1/4) - cycleTime m j/2) + K * exp (-T^(1/4)/4)`. -/
def PairedEstimate (m n : ℕ) (B E d T K : ℝ) : Prop :=
  ∀ {G X : Type} [MeasurableSpace X] {p j : ℕ} {B' b a Δ e : ℝ}
    {P Q : Model G X n p} {U V : G → Op n} {f g : X → Spike n p},
    Forms P Q U f B 1 Δ e → Forms Q P V g B 1 Δ e →
    Side n p B → Paired.TraceGap P Q U V j d →
    Δ^2/2 + e ≤ 1 → (1 ≤ j → Δ ≤ spacing j) → e ≤ E*Path.scale n →
    (j:ℝ) ≤ T^(1/8:ℝ) → 0 ≤ b → 0 ≤ a → ∀ (t : Design B B') (R : ℝ),
    Barrier (m := m) P Q
      (restrict t R P U (boundaryHorizon T) (Paired.cutoff b a))
      (restrict t R Q V (boundaryHorizon T) (Paired.cutoff b a))
      (fun _ => ENNReal.ofReal (Paired.price m j K T b a))

theorem paired_survival {T : ℕ → ℝ} (hm : 0 < m) (hB : 1 ≤ B)
    (hE : 0 ≤ E) (hd : 0 < d) (ht : Tendsto T atTop atTop)
    (ht' : ∀ᶠ n in atTop, T n ≤ log n/6) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, PairedEstimate m n B E d (T n) K := by
  let C := max (B^2) E
  obtain ⟨K,hK,hr⟩ := Paired.ready hm hB (le_max_left (B^2) E) hd m ht ht'
  refine ⟨K,hK,?_⟩
  filter_upwards [hr, Paired.drift_event ht ht' hE zero_lt_one,
    log_inf.eventually (eventually_ge_atTop 1)] with n hn hs hl
  intro G X mX p j B' b a Δ e P Q U V f g h₁ h₂ hp hgap hsmall hi he hj hb ha
  have he' : e ≤ C * log n * (n:ℝ)^(-1/3:ℝ) := by
    have hc : E ≤ C := le_max_right _ _
    have h := hc.trans (le_mul_of_one_le_right (hE.trans hc) hl)
    simpa only [Path.scale,neg_div] using
      he.trans (mul_le_mul_of_nonneg_right h (scale_pos hp.hn).le)
  exact hn.barrier h₁ h₂ hp hgap hsmall hi (hs j hj e he) he' hj hb ha

theorem paired_survival_clock (hm : 0 < m) (hB : 1 ≤ B) (hE : 0 ≤ E) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, PairedEstimate m n B E d (clock 1 n) K :=
  paired_survival hm hB hE hd (clock_inf (levels := fun _ => 1) tendsto_const_nhds)
    ((eventually_gt_atTop 0).mono fun _ hn => clock_bound hn 1)

end GraphClustering.Replicate
end
