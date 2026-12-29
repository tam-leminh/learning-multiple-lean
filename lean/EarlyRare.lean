module

public import EarlyThreshold

/-! The critical dimension cancels the number of candidates in the observable score test under the common reference law. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit GraphClustering.Cycle GraphClustering.Probe
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}
variable {v : ℝ}


def factor (m : ℕ) := 2 * exp (2+(m:ℝ)/2)

def Rare (m n p : ℕ) (b l : ℝ) : Prop :=
  ∀ H : Fin m → Op n, (∀ i, Controlled b (H i)) →
    ∀ j ≤ last l n, ∀ v : ℝ, 0 ≤ v → v ≤ clock l n →
      (standard m n p).real {Z | cycleTime m j + v ≤ score H j Z} ≤
        factor m * exp (-(m/2:ℝ) * s j - v)

theorem rare_ready (m : ℕ) (hb : 1 ≤ b) (hl : Tendsto levels atTop (𝓝 1)) :
    ∀ᶠ n in atTop, ∀ p, Side n p b → Rare m n p b (levels n) := by
  let C := max b (m:ℝ)
  have hbc : b ≤ C := le_max_left _ _
  have hc := hb.trans hbc
  have hc₀ : 0 < (m:ℝ)+1 := by positivity
  filter_upwards [lemma22_uniform (M := fun n => 4^searchHorizon n)
      (L := fun n => log n) hc hc₀ searchError_decay,
    log_inf.eventually (eventually_ge_atTop 1),
    (clock_inf hl).eventually (eventually_ge_atTop 1)] with n ho hn ht
  intro p hs H hH j hj v hv hv'
  let _ : NeZero n := ⟨hs.hn.ne'⟩
  let _ : NeZero p := ⟨hs.hp.ne'⟩
  have hh : ∀ i, WeightOK (H i) := fun i => (hH i).1
  have h4 : ∀ i, tr (H i ^ 4)/n ≤ C := fun i => (hH i).2.trans hbc
  have hu := hj.trans (last_search hs.hn ht)
  have hy := score_size (m := m) hs.hn ht hj (zero_le_one : (0:ℝ) ≤ 1)
    (k := v) (by rwa [abs_of_nonneg hv,one_mul])
  rw [abs_of_nonneg hv] at hy
  have hx := score_tail hh (Nat.pow_le_pow_right (by decide : 0 < 4) hu)
    zero_lt_one hc (le_max_right b _) (add_nonneg (time_nonneg m j) hv)
    hy (ho hn (noiseTerms p hh j) id (aspect hs hbc) (noise_hyp hh hs.hn hc h4 p _ j))
  simp only [one_pow,one_mul] at hx
  refine hx.trans ?_
  rw [factor,mul_assoc,mul_assoc,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold s; linarith [(cycleTime_bounds m j).1]))
    (by positivity)

variable {I : Type} {H : I → G → Op n} {L : ℕ → Finset I}

def trigger (m p : ℕ) (H : I → G → Op n) (L : ℕ → Finset I) (b : ℝ)
    (J : ℕ) (v : ℝ) : Set (View G m n p) :=
  ⋃ j ∈ Icc 1 J, ⋃ x ∈ L j,
    {w | (∀ i, Controlled b (H x (w.1 i))) ∧ cycleTime m j + v ≤ score (H x ∘ w.1) j w.2}

omit [MeasurableSpace G] in
theorem trigger_mem {J : ℕ} {w : View G m n p} {x : I}
    (hj : j ∈ Icc 1 J) (hx : x ∈ L j) (h : ∀ i, Controlled b (H x (w.1 i)))
    (hh : cycleTime m j + v ≤ score (H x ∘ w.1) j w.2) :
    w ∈ trigger m p H L b J v :=
  Set.mem_iUnion₂.mpr ⟨j,hj,Set.mem_iUnion₂.mpr ⟨x,hx,h,hh⟩⟩

theorem trigger_meas [Fintype G] [MeasurableSingletonClass G] (m p : ℕ)
    (H : I → G → Op n) (L : ℕ → Finset I) (b : ℝ) (J : ℕ) (v : ℝ) :
    MeasurableSet (trigger m p H L b J v) := by
  refine MeasurableSet.biUnion (Set.to_countable _) fun j _ => ?_
  have hcount : {x | x ∈ L j}.Countable := (L j).countable_toSet
  refine MeasurableSet.biUnion hcount fun x _ => ?_
  have hctrl : MeasurableSet {g : Fin m → G | ∀ i, Controlled b (H x (g i))} :=
    Set.to_countable _ |>.measurableSet
  have hmat : Measurable fun w : View G m n p => H x ∘ w.1 := (measurable_of_countable (fun g : Fin m → G => H x ∘ g)).comp
    measurable_fst
  exact (hctrl.preimage measurable_fst).inter
    (measurableSet_le measurable_const (mscore_joint hmat measurable_snd j))

omit [MeasurableSpace G] in
theorem trigger_conditional (hr : Rare m n p b l) (hm : m = 2*d)
    (hc : ∀ j, ((L j).card : ℝ) ≤ C * exp (d * s j))
    (hv : 0 ≤ v) (hv' : v ≤ clock l n)
    (H : I → G → Op n) (g : Fin m → G) :
    (standard m n p).real (Prod.mk g ⁻¹' trigger m p H L b (last l n) v) ≤
      (last l n:ℝ) * (C * factor m * exp (-v)) := by
  have he : (m:ℝ) = 2*d := by exact_mod_cast hm
  have hf : 0 ≤ factor m := by unfold factor; positivity
  unfold trigger
  simp only [Set.preimage_iUnion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [← show (∑ _j ∈ Icc 1 (last l n), C * factor m * exp (-v)) =
    (last l n:ℝ) * (C * factor m * exp (-v)) by simp [sum_const,nsmul_eq_mul]]
  refine sum_le_sum fun j hj => (measureReal_biUnion_finset_le _ _).trans ?_
  let y := factor m * exp (-(m/2:ℝ)*s j-v)
  have hy : 0 ≤ y := mul_nonneg hf (exp_pos _).le
  refine le_trans (b := ∑ _x ∈ L j, y) (sum_le_sum fun x _ => ?_) ?_
  · by_cases hh : ∀ i, Controlled b (H x (g i))
    · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
        (hr (H x ∘ g) hh j (mem_Icc.mp hj).2 v hv hv')
      exact fun _ h' => h'.2
    · have ho : (Prod.mk g ⁻¹' {w : View G m n p | (∀ i, Controlled b (H x (w.1 i))) ∧
          cycleTime m j + v ≤ score (H x ∘ w.1) j w.2}) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h' => hh h'.1
      rw [ho,measureReal_empty]
      exact hy
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hc j) hy).trans_eq ?_
  unfold y
  rw [he]
  have hu : exp (d * s j) * exp (-(2*(d:ℝ)/2)*s j-v) = exp (-v) := by
    rw [← exp_add]; congr 1; ring
  rw [← hu]
  ring

def coeff (m : ℕ) (C : ℝ) := C * factor m / log 2

theorem trigger_bound [Fintype G] [MeasurableSingletonClass G] [IsProbabilityMeasure q]
    (hr : Rare m n p b l) (hm : m = 2*d) (ht : 1 ≤ clock l n)
    (hC : 0 ≤ C) (hc : ∀ j, ((L j).card : ℝ) ≤ C * exp (d * s j))
    (hv : 0 ≤ v) (hv' : v * sigma m (clock l n) ≤ clock l n) (H : I → G → Op n) :
    reference q m n p (trigger m p H L b (last l n) (v*sigma m (clock l n))) ≤
      ENNReal.ofReal (rareCost m (clock l n) (coeff m C) v) := by
  have h2 : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hf : 0 ≤ factor m := by unfold factor; positivity
  rw [reference,Measure.prod_apply (trigger_meas _ _ _ _ _ _ _)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (rareCost m (clock l n)
    (coeff m C) v)) ?_).trans (by simp)
  intro g
  dsimp only
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (trigger_conditional hr hm hc (mul_nonneg hv (sqrt_nonneg _)) hv' H g).trans ?_
  rw [rareCost,coeff,neg_mul,sigma]
  have hn : (last l n:ℝ) ≤ (1+clock l n)/log 2 :=
    (le_div_iff₀ h2).mpr ((Replicate.last_scale ht).trans (by linarith))
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)

end GraphClustering.Early
end
