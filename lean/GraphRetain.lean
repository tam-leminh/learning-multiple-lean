module

public import GraphInputs
public import MatrixInputsEvent

/-! The simultaneous event for graph search in Lemma 7(i). The first graph supplies
the common candidate list. Each replicate uses its own fitted matrix and Gaussian direction. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphRetain

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphInputs ProbabilityTheory

variable {ℓ n p : ℕ} {F : Classes ℓ} {B₁ B₂ A b : ℝ}
variable {P : Population ℓ} {levels : ℕ → ℝ}

def bounded (n ℓ : ℕ) : Set (PairTest.Vertex n ℓ) :=
  {v | ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2}

theorem bounded_measurable (n ℓ : ℕ) : MeasurableSet (bounded n ℓ) := by
  rw [bounded, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc

theorem walk_bounded (P : Population ℓ) (θ : Graph n → Param ℓ) :
    Path.Basis.walkLaw P θ (bounded n ℓ)ᶜ = 0 := by
  simp only [Path.Basis.walkLaw, Path.experiment, sum_apply, smul_apply, smul_eq_mul]
  refine sum_eq_zero fun x _ => sum_eq_zero fun g _ => sum_eq_zero fun h _ =>
    mul_eq_zero_of_right _ ?_
  rw [Path.Basis.withLoadings, Measure.map_apply (by fun_prop) (bounded_measurable n ℓ).compl]
  have hi : ∀ᵐ a ∂PairTest.loadingLaw P.b x, ∀ i, a i ∈ Set.Icc (0:ℝ) 2 :=
    ae_all_iff.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun j => P.b (x j).1) (i := i)).eventually (P.support _)
  exact ae_iff.mp hi

def radius (p n : ℕ) (b : ℝ) : Set (Probe.E p) :=
  {w | Three.Radial (MatrixInputs.threshold b n) w}

theorem radius_measurable (p n : ℕ) (b : ℝ) : MeasurableSet (radius p n b) := by
  simp only [radius, Three.Radial, ← Real.norm_eq_abs]
  exact measurableSet_le ((measurable_id.norm.pow_const 2).sub measurable_const).norm
    measurable_const

theorem radius_bound (hb : 1 ≤ b) (hs : Probe.Side n p b) :
    stdGaussian (Probe.E p) (radius p n b)ᶜ ≤ MatrixInputs.cost 1 b n := by
  have hk := MatrixInputs.threshold_pos hb hs.hn
  have ht := (MatrixInputs.threshold_size hb hs).2
  refine (measure_mono ?_).trans
    ((Three.deviation_tail univ hs.hp hk (by linarith)).trans ?_)
  · intro w hw
    change MatrixInputs.threshold b n * √p ≤ |Three.deviation univ w|
    rw [← Three.norm_dev]
    exact (lt_of_not_ge hw).le
  rw [MatrixInputs.cost, Nat.cast_one, one_mul]
  exact mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≤ 8) _

theorem radius_norm (hb : 1 ≤ b) (hs : Probe.Side n p b)
    {w : Probe.E p} (hw : w ∈ radius p n b) :
    |w.ofLp ⬝ᵥ w.ofLp / p - 1| ≤ Path.scale n := by
  have hk := MatrixInputs.threshold_pos hb hs.hn
  have hu : Three.Radial (2 * MatrixInputs.threshold b n) w :=
    le_trans hw (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
  have ht := hu.compare hs.hn hs.hp hb hs.aspect (by positivity)
  rw [Three.U, Probe.scaled_sq, MatrixInputs.threshold_ratio hb hs.hn] at ht
  rw [inner_dot, real_inner_self_eq_norm_sq]
  linarith [abs_nonneg (‖w‖^2 / p - 1)]

theorem walk_retain {θ : Graph n → Param ℓ} [IsProbabilityMeasure (Path.Basis.walkLaw P θ)]
    {G : Set (PairTest.Vertex n ℓ)} (hG : MeasurableSet G) {e : ℝ}
    (he : 1 - e ≤ (Path.Basis.walkLaw P θ).real G) :
    Path.Basis.walkLaw P θ (G ∩ bounded n ℓ)ᶜ ≤ ENNReal.ofReal e := by
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ?_
  rw [walk_bounded, add_zero, ← ofReal_measureReal, probReal_compl_eq_one_sub hG]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem prod_retain {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : Set X} {V : Set Y} {u v : ℝ≥0∞}
    (hu : μ Uᶜ ≤ u) (hv : ν Vᶜ ≤ v) : μ.prod ν (U ×ˢ V)ᶜ ≤ u + v := by
  refine (measure_mono (t := Uᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Vᶜ) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · intro z hz
    by_cases h : z.1 ∈ U
    · exact Or.inr ⟨Set.mem_univ _, fun hy => hz ⟨h,hy⟩⟩
    exact Or.inl ⟨h,Set.mem_univ _⟩
  rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul]
  exact add_le_add hu hv

theorem iid_retain (m : ℕ) {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {U : Set X} {u : ℝ≥0∞}
    (hm : MeasurableSet U) (hu : μ Uᶜ ≤ u) :
    iid m μ {x | ∀ i, x i ∈ U}ᶜ ≤ (m:ℝ≥0∞) * u := by
  let bad (i : Fin m) := (fun x : Fin m → X => x i) ⁻¹' Uᶜ
  refine (measure_mono (t := ⋃ i, bad i) ?_).trans
    ((measure_iUnion_fintype_le _ _).trans ?_)
  · intro x hx
    by_contra h
    exact hx fun i => not_not.mp fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hh (i : Fin m) : iid m μ (bad i) ≤ u :=
    ((measurePreserving_eval (fun _ => μ) i).measure_preimage hm.compl.nullMeasurableSet).le.trans hu
  refine (sum_le_sum (fun i _ => hh i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

def cost (m : ℕ) (b W : ℝ) (n : ℕ) : ℝ≥0∞ :=
  m * (MatrixInputs.cost 1 b n + ENNReal.ofReal (W / n))

theorem cost_zero (m : ℕ) (hb : 1 ≤ b) (W : ℝ) :
    Tendsto (cost m b W) atTop (𝓝 0) := by
  have hw : Tendsto (fun n : ℕ => ENNReal.ofReal (W / n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_const_nhds (x := W) |>.div_atTop tendsto_natCast_atTop_atTop)
  have hu := (MatrixInputs.cost_zero 1 hb).add hw
  unfold cost
  simpa only [zero_add, mul_zero] using
    ENNReal.Tendsto.const_mul (a := m) hu (Or.inr (by finiteness))

theorem retain_explicit [NeZero ℓ] (m : ℕ) [NeZero m] (S : Setup F B₁)
    (hB : B₁ < B₂) (hB' : B₂ < 1) (hb : 1 ≤ b) (hA : 0 < A)
    (hw : Window levels A) (g : Given) :
    ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ ∃ W : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Probe.Side n p b → ∀ P ∈ F.atLevel (levels n),
      let law := Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)
      IsProbabilityMeasure law ∧
      ∃ E : Set (Fin m → Probe.E p × PairTest.Vertex n ℓ), MeasurableSet E ∧
        iid m ((stdGaussian (Probe.E p)).prod law) Eᶜ ≤ cost m b W n ∧
        ∀ x ∈ E, let ξ := CandidateNet.fit F (x 0).2.1.2.1
                 Quality S n P ξ g C (levels n) ∧
                 ∀ i, Control F B₁ B₂ P ξ (x i).2 (fun j => (x i).1 j) (levels n) K := by
  obtain ⟨T,D,c,W,_,_,_,_,hlaw⟩ := good_law S hB hB' zero_lt_one
  let C := max T 1
  have hC : 1 ≤ C := le_max_right _ _
  obtain ⟨K,hK,hcontrol⟩ := control_eventually S hB hB' T C D c A b hA.le
  refine ⟨C,K,hC,hK,W,?_⟩
  filter_upwards [hlaw,hcontrol,S.ready hw hA hC,hw.2,
    hw.1.eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    (clock_inf hw.1).eventually (eventually_ge_atTop 1)] with n hl hc hr ha hu ht
  intro p hs P hP law
  obtain ⟨hprob,hmeas,hgood⟩ := hl P _ hP hu
  rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hgood
  let U := radius p n b ×ˢ (Good F B₁ B₂ D c T P ∩ bounded n ℓ)
  have hm : MeasurableSet U := (radius_measurable p n b).prod (hmeas.inter (bounded_measurable n ℓ))
  refine ⟨hprob,{x | ∀ i, x i ∈ U},?_,?_,?_⟩
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => hm.preimage (measurable_pi_apply i)
  · exact iid_retain m hm (prod_retain (radius_bound hb hs) (walk_retain hmeas hgood))
  intro x hx ξ
  have hξ := fit_box F hs.hn (x 0).2.1.2.1
  have hd : dist ξ P.η ≤ C * CandidateNet.noise n :=
    (paramDistance_bounds ξ P.η).1.trans ((hx 0).2.1.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)))
  refine ⟨S.quality hr hC (last_search hs.hn ht) hP hξ hd g,?_⟩
  rw [← rho_eq hs.hn] at ha
  exact fun i => hc p hs P _ hP hu ha ξ hξ hd _ _ (hx i).2.1 (hx i).2.2
    (radius_norm hb hs (hx i).1)

theorem retain [NeZero ℓ] (m : ℕ) [NeZero m] (S : Setup F B₁)
    (hB : B₁ < B₂) (hB' : B₂ < 1) (hb : 1 ≤ b) (hA : 0 < A)
    (hw : Window levels A) (g : Given) :
    ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ ∃ cost : ℕ → ℝ≥0∞, Tendsto cost atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Probe.Side n p b → ∀ P ∈ F.atLevel (levels n),
      let law := Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)
      IsProbabilityMeasure law ∧
      ∃ E : Set (Fin m → Probe.E p × PairTest.Vertex n ℓ), MeasurableSet E ∧
        iid m ((stdGaussian (Probe.E p)).prod law) Eᶜ ≤ cost n ∧
        ∀ x ∈ E, let ξ := CandidateNet.fit F (x 0).2.1.2.1
                 Quality S n P ξ g C (levels n) ∧
                 ∀ i, Control F B₁ B₂ P ξ (x i).2 (fun j => (x i).1 j) (levels n) K := by
  obtain ⟨C,K,hC,hK,W,he⟩ := retain_explicit m S hB hB' hb hA hw g
  exact ⟨C,K,hC,hK,cost m b W,cost_zero m hb W,he⟩

end GraphClustering.GraphRetain
end
