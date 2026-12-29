module

public import PathRawBits

/-! Rounding each posterior uniform to an independent fair-bit word.
The exponent is arbitrary and the estimate holds conditionally on the raw data. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory Finset GraphClustering.Degree GraphClustering.LocalLaw
open GraphClustering.PairTest GraphClustering.GraphSample
open scoped ENNReal Classical
namespace GraphClustering.Path.Raw

variable {n ℓ j : ℕ} {δ R M : ℝ}

def encode (j : ℕ) (u : GraphSample.Seed n) : Words n j :=
  fun i => BitPosterior.cell (n^j) (u i)

theorem encode_preserving (n j : ℕ) :
    MeasurePreserving (encode j) (GraphSample.coins n) (wordLaw n j) :=
  GraphSample.iid_map (BitPosterior.cell_preserving (n^j)) n

private theorem round_rate (hn : 0 < n) (hj : M + 1 ≤ (j:ℝ)) :
    (n:ℝ) / BitPosterior.N (n^j) ≤ (n:ℝ)^(-M) := by
  have hN : n^j ≤ BitPosterior.N (n^j) :=
    (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (n^j)).trans
      ((Nat.le_succ _).trans (BitPosterior.N_bounds (n^j)).1)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by positivity
  refine (div_le_div_of_nonneg_left h₀.le (show (0:ℝ) < (n:ℝ)^j by positivity)
    (by exact_mod_cast hN)).trans ?_
  calc
    _ = (n:ℝ)^((1:ℝ)-j) := by rw [Real.rpow_sub h₀,Real.rpow_one,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [hj])

variable [NeZero ℓ]

set_option maxHeartbeats 600000 in
theorem measurable_generate (θ : Graph n → Param ℓ) : Measurable (generate (j := j) θ) := by
  have hg : Measurable (fun w : Point n ℓ × Words n j =>
      drawBits (θ w.1.2.1) w.1.2.1 w.2) :=
    (measurable_of_countable (fun z : Graph n × Words n j => drawBits (θ z.1) z.1 z.2)).comp
      (measurable_fst.snd.fst.prodMk measurable_snd)
  exact (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk hg)).prodMk
    measurable_fst.snd.snd

private theorem augment_measurable {θ : Graph n → Param ℓ}
    (hδ : 0 < δ) (hθ : ∀ g, InBox δ R (θ g)) : Measurable (augment θ) := by
  have hm : Measurable (fun z : Graph n × Seed n => indices (θ z.1) z.1 z.2) := by
    refine measurable_from_prod_countable_right fun g => Measurable.of_eval fun i => ?_
    exact (measurable_sample (fun k => (posterior_pos hδ (hθ g) (Degree.degree g i) k).le)
      (posterior_sum hδ (hθ g) _)).comp (measurable_pi_apply i)
  exact (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    (hm.comp (measurable_fst.snd.fst.prodMk measurable_snd)))).prodMk
      measurable_fst.snd.snd

open BitPosterior (point cell_preserving sample_error N)

private theorem round_conditional {θ : Graph n → Param ℓ} (hδ : 0 < δ)
    (hθ : ∀ g, InBox δ R (θ g)) (x : Point n ℓ) :
    coins n {u | generate θ (x,encode j u) ≠ augment θ (x,u)} ≤
      ENNReal.ofReal ((ℓ:ℝ) * (n / (N (n^j):ℝ))) := by
  let g := x.2.1
  let r (i : Fin n) := posterior (θ g) (Degree.degree g i)
  let V (i : Fin n) := {v | sample (r i) (point (BitPosterior.cell (n^j) v)) ≠ sample (r i) v}
  let E (i : Fin n) := (fun u : Seed n => u i) ⁻¹' V i
  have hsub : {u | generate θ (x,encode j u) ≠ augment θ (x,u)} ⊆ ⋃ i, E i := by
    intro u hu
    by_contra h
    have he : drawBits (θ g) g (encode j u) = indices (θ g) g u := by
      funext i
      exact not_ne_iff.mp (fun hi => h (Set.mem_iUnion.mpr ⟨i,hi⟩))
    exact hu (Prod.ext (Prod.ext rfl (Prod.ext rfl he)) rfl)
  have hl (i : Fin n) :
      coins n (E i) ≤ (ℓ:ℝ≥0∞) * ENNReal.ofReal (1 / (N (n^j):ℝ)) := by
    have hr (k) : 0 ≤ r i k := (posterior_pos hδ (hθ g) _ k).le
    have ht : ∑ k, r i k = 1 := posterior_sum hδ (hθ g) _
    have hm := measurable_sample hr ht
    have hv : MeasurableSet (V i) := (measurableSet_eq_fun
      (hm.comp ((measurable_of_countable point).comp (cell_preserving (n^j)).measurable)) hm).compl
    exact ((measurePreserving_eval (fun _ : Fin n => GraphSample.unit) i).measure_preimage
      hv.nullMeasurableSet).le.trans (sample_error (n^j) hr ht)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le ..).trans
    ((sum_le_sum fun i _ => hl i).trans_eq ?_))
  have hN : (0:ℝ) < N (n^j) := by exact_mod_cast NeZero.pos (N (n^j))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos hN,
    ENNReal.ofReal_div_of_pos hN]
  simp [div_eq_mul_inv,mul_left_comm]

theorem round_error (hδ : 0 < δ) (hn : 0 < n) (hj : M + 1 ≤ (j:ℝ))
    (μ : Measure (Point n ℓ)) [IsProbabilityMeasure μ] {θ : Graph n → Param ℓ}
    (hθ : ∀ g, InBox δ R (θ g)) :
    (μ.prod (GraphSample.coins n)).real {w | generate θ (w.1,encode j w.2) ≠ augment θ w} ≤
      (ℓ:ℝ)*(n:ℝ)^(-M) := by
  have hm : MeasurableSet {w | generate θ (w.1,encode j w.2) ≠ augment θ w} :=
    (measurableSet_eq_fun ((measurable_generate θ).comp
      (measurable_fst.prodMk ((encode_preserving n j).measurable.comp measurable_snd)))
      (augment_measurable hδ hθ)).compl
  rw [measureReal_def,Measure.prod_apply hm]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (b := ENNReal.ofReal ((ℓ:ℝ)*(n:ℝ)^(-M))) ?_) (ENNReal.toReal_ofReal (by positivity)).le
  exact (lintegral_mono (fun x => (round_conditional (j := j) hδ hθ x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (round_rate hn hj)
      (Nat.cast_nonneg ℓ))))).trans_eq (by simp)

end GraphClustering.Path.Raw
end
