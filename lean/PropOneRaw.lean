module

public import PropOneDecision
public import PropOneFix

/-! From the two conditional bounds to the failure probability in the one-network experiment. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood GraphClustering.Replicate GraphClustering.Reference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {P : Population ℓ}
variable {x : Draw n ℓ} {z : Loads n} {w : E p} {g : Graph n} {u : Fin n → Fin ℓ}
variable {δ R b α C A B B₁ B₂ η D c s ν Λ d ε : ℝ}
variable {t a r : ℝ} {v : Vertex n ℓ} {K : Op n}


def errorEvent (P : Population ℓ) (B₂ s t α a : ℝ) (n p : ℕ) :
    Set ((E p × Vertex n ℓ) × Pair n p) :=
  missSet P a (decideSigns P B₂ s t α)

theorem error_meas (P : Population ℓ) (B₂ s t α a : ℝ) (n p : ℕ) :
    MeasurableSet (errorEvent P B₂ s t α a n p) :=
  missSet_meas P a _ (decide_meas P B₂ s t α)

theorem errors_at (hα : α ∈ Set.Icc (0:ℝ) 1) (P : Population ℓ) (B₂ s t a : ℝ)
    (v : Vertex n ℓ) (w : E p) :
    (twoNoise n p).real {e | ((w,v),e) ∈ errorEvent P B₂ s t α a n p} =
      (twoNoise n p).real (badPair P (cutOp P B₂ s v.1.2.1 v.1.2.2) t α a v w) := by
  have hh : (√α)^2 + (√(1-α))^2 = 1 := by
    rw [sq_sqrt hα.1,sq_sqrt (sub_nonneg.mpr hα.2),add_sub_cancel]
  refine Eq.trans ?_ ((split_preserving hh).measureReal_preimage
    (badPair_meas P (cutOp P B₂ s v.1.2.1 v.1.2.2) t α a v w).nullMeasurableSet)
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq,errorEvent,missSet,decideSigns,split_signal P _ _ _ hα,
    Set.mem_preimage,badPair,shifted]

theorem outer_draw [IsProbabilityMeasure (Empirical.law P n)]
    {U : Set (Vertex n ℓ)} (hU : MeasurableSet U)
    (hp : 1 - 95/(n:ℝ) ≤ (Empirical.law P n).real U)
    (he : 0 < ε) (hm : (Empirical.law P n).real {v | ¬ Many v.2} ≤ ε)
    (hw : (stdGaussian (E p)).real {w | centered η w}ᶜ ≤ 1/(n:ℝ)^4) :
    let S := {w : E p | centered η w} ×ˢ (U ∩ {v : Vertex n ℓ | Many v.2})
    MeasurableSet S ∧ (drawLaw P n p).real Sᶜ ≤ 1/(n:ℝ)^4 + (95/(n:ℝ) + ε) := by
  intro S
  have hS : MeasurableSet S :=
    (centered_m η).prod (hU.inter (measurable_many.preimage measurable_snd))
  refine ⟨hS,?_⟩
  refine le_trans (by_sections (μ := stdGaussian (E p)) (ρ := Empirical.law P n)
    hS.compl (centered_m η) (show 0 ≤ 95/(n:ℝ)+ε by positivity) ?_) (add_le_add_left hw _)
  intro w h
  have hh : (Empirical.law P n).real Uᶜ ≤ 95/(n:ℝ) := by
    rw [measureReal_compl hU,probReal_univ]
    linarith only [hp]
  refine (measureReal_mono (s₂ := Uᶜ ∪ {v | ¬ Many v.2}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hh hm))
  intro v hv
  by_cases H : v ∈ U
  · exact Or.inr fun h' => hv ⟨h,H,h'⟩
  · exact Or.inl H

/-- A single choice of the parameters works for every requested
failure probability and all large dimensions in the aspect band. -/
theorem raw_guarantee [NeZero ℓ] (P : Population ℓ) (hb : 1 ≤ b)
    (hB : P.B < 1) (hl : 1 < P.ν^2*P.Phi) :
    ∃ B₂ s t α a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p, Side n p b →
      ((drawLaw P n p).prod (twoNoise n p)).real (errorEvent P B₂ s t α a n p) ≤ ε := by
  obtain ⟨α,A,t,hα,hα',hA,ha,ht,ht'⟩ := signal_choice hl
  obtain ⟨B₂,s,_,hG⟩ := good_weights hB ha
  obtain ⟨a,C,η,h₀,hC,hη,hc⟩ := conditional_error P hα hα' hA hb s B₂ ht ht'
  refine ⟨B₂,s,t,α,a,h₀,?_⟩
  intro ε hε
  have he : 0 < ε/5 := by positivity
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ : Tendsto (fun n : ℕ => 1/(n:ℝ)^4) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 4 ≠ 0)] using
      (((tendsto_const_nhds (x := (1:ℝ))).div_atTop hN).pow 4)
  have h₂ := (tendsto_const_nhds (x := (95:ℝ))).div_atTop hN
  have h₃ := (tendsto_const_nhds (x := C)).div_atTop hN
  filter_upwards [hG,centered_prob hb hη,many_loads P _ he,hc _ he,
    h₁.eventually (ge_mem_nhds he),h₂.eventually (ge_mem_nhds he),h₃.eventually (ge_mem_nhds he)]
    with n hg hw hm hn h₁' h₂' h₃' p hp
  obtain ⟨hpr,U,hU,hpU,hready⟩ := hg
  have : IsProbabilityMeasure (drawLaw P n p) := by unfold drawLaw; infer_instance
  obtain ⟨hS,hprS⟩ := outer_draw hU hpU he hm (hw p hp)
  refine le_trans (by_sections (error_meas P B₂ s t α a n p) hS
    (show 0 ≤ ε/5 + C/n by positivity) ?_) ?_
  · rintro ⟨w,v⟩ ⟨hw',hv,hv'⟩
    rw [errors_at ⟨hα.le,hα'.le⟩]
    exact hn p hp v w (hready v hv) hv' hw'
  · exact (add_le_add_left hprS _).trans (by linarith only [h₁',h₂',h₃'])

theorem recovery_rules [NeZero ℓ] (P : Population ℓ) (hb : 1 ≤ b)
    (hB : P.B < 1) (hl : 1 < P.ν^2*P.Phi) :
    ∃ (a : ℝ) (f : ∀ n p : ℕ, LoadingPath.Obs n p → Spins n),
      0 < a ∧ (∀ n p, Measurable (f n p)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p, Side n p b → miss P (f n p) a ≤ ε := by
  obtain ⟨B₂,s,t,α,a,ha,hr⟩ := raw_guarantee P hb hB hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (fix_seed P)
  have h (n p : ℕ) : ∃ f : LoadingPath.Obs n p → Spins n, Measurable f ∧
      (N ≤ n → miss P f a ≤ ((drawLaw P n p).prod (twoNoise n p)).real
        (errorEvent P B₂ s t α a n p)) := by
    by_cases hn : N ≤ n
    · obtain ⟨f,hm,hf⟩ := hN n hn p a (decideSigns P B₂ s t α) (decide_meas P B₂ s t α)
      exact ⟨f,hm,fun _ => hf⟩
    exact ⟨fun _ _ => false,measurable_const,fun hh => False.elim (hn hh)⟩
  choose f hm hf using h
  refine ⟨a,f,ha,hm,?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop N,hr ε hε] with n hn hu p hp
  exact (hf n p hn).trans (hu p hp)

end GraphClustering.Recovery
end
