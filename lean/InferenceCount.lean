module

public import InferenceEmpty
public import InferencePrior
public import InferenceDiagonal

/-! The necessity assertion of Theorem 2, including its almost sure consequence. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Inference

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}
variable [NeZero ℓ]


theorem boundary_best (h : Region P a u U z r K) (hmd : m < 2*dimension ℓ g) (hb : 1 ≤ b)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) (he' : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p : ℕ, ⨆ _ : Probe.Side n p b,
      best (uniform z r) (fun x => graphView (h.pop 1 x) m n p) Interval.coord (ε n))
      atTop (𝓝 0) := by
  by_cases hm : m = 0
  · subst m
    let _ := uniform_prob z h.radius
    have ht : Tendsto (fun n => cubeCost i j g r K * ε n) atTop (𝓝 0) := by
      simpa using he'.const_mul (cubeCost i j g r K)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (penalty_zero ht)
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [prior_kernel h 0 (tendsto_const_nhds (x := 1)),
      he'.eventually_le_const zero_lt_one] with n hh hen
    refine iSup_le fun p => iSup_le fun _ => ?_
    let _ := (hh p).2
    exact empty_best h.prior (he n) hen
  let _ : NeZero m := ⟨hm⟩
  obtain ⟨c₀,hc,hh⟩ := graph_necessity h hmd hb
  exact hh _ (critical_one hc.le) ε he he'

theorem boundary_ae (h : Region P a u U z r K) (hmd : m < 2*dimension ℓ g) (hb : 1 ≤ b)
    {p : ℕ → ℕ} (hs : ∀ᶠ n in atTop, Probe.Side n (p n) b)
    (f : ∀ n, Estimator (View (Likelihood.Visible n ℓ) m n (p n))) :
    ∀ᵐ x ∂uniform z r, ¬∀ e : ℝ, 0 < e →
      Tendsto (fun n => chance (fun y => graphView (h.pop 1 y) m n (p n))
        (fun y => (h.pop 1 y).covariance) e (f n) x) atTop (𝓝 1) := by
  let F := fun n e => chance (fun y => graphView (h.pop 1 y) m n (p n))
    Interval.coord e (f n)
  have hm : ∀ᶠ n in atTop, ∀ e : ℝ, Measurable (F n e) := by
    filter_upwards [prior_kernel h m (tendsto_const_nhds (x := 1))] with n hn
    let _ := (hn (p n)).2
    exact fun e => chance_meas (hn (p n)).1 h.prior.target e (f n)
  have hinc : ∀ᵐ x ∂uniform z r, ¬∀ e : ℝ, 0 < e →
      Tendsto (fun n => F n e x) atTop (𝓝 1) := by
    refine ae_inconsistent _ _ hm fun ε he he' =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (boundary_best h hmd hb ε he he') (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hs] with n hn
    exact (chance_le _ _ _ _ _).trans (le_iSup_of_le (p n) (le_iSup_of_le hn le_rfl))
  filter_upwards [hinc,target_ae h 1] with x hx ht
  simp only [F,chance,ht] at hx ⊢
  exact hx

theorem all_tolerances (h : Region P a u U z r K) (hmd : m < 2*dimension ℓ g) (hb : 1 ≤ b)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p : ℕ, ⨆ _ : Probe.Side n p b,
      best (uniform z r) (fun x => graphView (h.pop 1 x) m n p) Interval.coord (ε n))
      atTop (𝓝 0) := by
  let w := fun n : ℕ => |ε n| + 1/((n:ℝ)+1)
  have hw (n : ℕ) : 0 < w n := by unfold w; positivity
  have hw' : Tendsto w atTop (𝓝 0) := by
    simpa [w] using he.abs.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (boundary_best h hmd hb w hw hw') (fun _ => bot_le) fun n =>
    iSup_mono fun p => iSup_mono fun _ => iSup_mono fun f =>
      lintegral_mono fun x => measure_mono fun y hy => ?_
  exact le_trans hy ((le_abs_self (ε n)).trans (le_add_of_nonneg_right (by positivity)))

/-- One fixed prior works for all sample counts below twice the dimension. -/
def Necessary (ℓ : ℕ) (g : Given) {Θ : Type} [MeasurableSpace Θ] (μ : Measure Θ)
    (θ : Θ → Population ℓ) : Prop :=
  ∀ m : ℕ, m < 2*dimension ℓ g → ∀ b : ℝ, 1 ≤ b →
    (∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n => ⨆ p : ℕ, ⨆ _ : Probe.Side n p b,
        best μ (fun x => graphView (θ x) m n p) (fun x => (θ x).covariance) (ε n))
        atTop (𝓝 0)) ∧
    (∀ p : ℕ → ℕ, (∀ᶠ n in atTop, Probe.Side n (p n) b) →
      ∀ f : ∀ n, Estimator (View (Likelihood.Visible n ℓ) m n (p n)),
      ∀ᵐ x ∂μ, ¬∀ e : ℝ, 0 < e →
        Tendsto (fun n => chance (fun y => graphView (θ y) m n (p n))
          (fun y => (θ y).covariance) e (f n) x) atTop (𝓝 1))

theorem necessary (h : Region P a u U z r K) :
    Necessary ℓ g (uniform z r) (h.pop 1) := by
  intro m hmd b hb
  refine ⟨?_,fun _ hs f => boundary_ae h hmd hb hs f⟩
  intro ε he
  simp_rw [best_target h 1]
  exact all_tolerances h hmd hb ε he

theorem count_region (hij : i < j) (g : Given) (ha : 0 < a) (ha' : a < |P.τ|)
    (hu : |P.τ| < u) (hu' : u < 1) (hb : P.B < 1) (hU : U ∈ 𝓝 (independent P)) :
    ∃ z : Point i j g, ∃ r K : ℝ, ∃ h : Region P a u U z r K,
      IsProbabilityMeasure (uniform z r) ∧
      (∀ x, Shared P g a u (h.pop 1 x)) ∧ Necessary ℓ g (uniform z r) (h.pop 1) := by
  obtain ⟨z,r,K,h⟩ := region hij g ha ha' hu hu' hb hU
  exact ⟨z,r,K,h,uniform_prob _ h.radius,shared h,necessary h⟩

end GraphClustering.Inference
end
