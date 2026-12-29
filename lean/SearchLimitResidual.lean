module

public import SearchLimit

/-! Residual scores on the original noise matrices. Only symmetry and two trace bounds are needed. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

open GraphClustering.Cycle GraphClustering.Coupling

variable {m n p J : ℕ} {G : Fin m → Path.Mat n} {C δ u : ℝ} {T : ℕ → ℝ}


theorem Matched.push {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] {N : ℕ → Ω → ℝ} {B : ℕ → Ω' → ℝ}
    (h : Matched m J P N u δ) {f : Ω → Ω'} (hf : MeasurePreserving f P Q)
    (hm : ∀ i, Measurable (B i)) (he : ∀ i ≤ J, ∀ z, N i z = B i (f z)) :
    Matched m J Q B u δ := by
  obtain ⟨ρ,hρ,hf'⟩ := h.joint
  let _ := hρ.prob
  have hh := hf.measurable.comp (measurable_fst : Measurable (Prod.fst : Ω × Vector J → Ω))
  let g := fun z : Ω × Vector J => (f z.1,z.2)
  have hp : HasLaw Prod.fst P ρ := ⟨measurable_fst.aemeasurable,hρ.left⟩
  refine ⟨hm,ρ.map g,⟨(Measure.fst_map_prodMk hh measurable_snd).trans
    (hf.hasLaw.comp hp).map_eq,(Measure.snd_map_prodMk hh measurable_snd).trans hρ.right⟩,?_⟩
  rw [measureReal_def,Measure.map_apply (show Measurable g from hh.prodMk measurable_snd) (failure_meas hm _ _),
    ← measureReal_def]
  refine (measureReal_mono ?_).trans hf'
  rintro z ⟨i,hi,hh⟩
  exact ⟨i,hi,by rw [he i hi]; exact hh⟩

def residual (G : Fin m → Path.Mat n) (i : ℕ) (z : Blocks (Fin m) n (Fin p)) :=
  ∑ r : Fin m, weightedScore (4^i) (fun _ => 1) (G r) (noiseMatrix (z r))

theorem residual_zero (G : Fin m → Path.Mat n) (z : Blocks (Fin m) n (Fin p)) :
    residual G 0 z = 0 := by simp [residual,weightedScore]

theorem residual_meas (G : Fin m → Path.Mat n) (i : ℕ) :
    Measurable (residual (p := p) G i) := by
  have h := (Replicate.mscore (p := p) (fun r => Replicate.operator (G r)) i).comp
    (Replicate.bundle_law m n p).measurable
  unfold residual
  simpa only [Function.comp_def,Replicate.score,Replicate.entries_operator,Replicate.bundle,
    WithLp.ofLp_toLp] using h

def zeroArray (p J : ℕ) (h : ∀ i, (G i).IsSymm) : PrefixArray m n J (Fin p) :=
  fun x => ⟨G x.2,h x.2,0,le_rfl,0,0,throughOrder (4 ^ (x.1.val))⟩

theorem zero_prefix (h : ∀ i, (G i).IsSymm) (h₂ : ∀ i, ((G i)^2).trace = (n:ℝ)) (p J : ℕ) :
    Prefix (4^J) (zeroArray p J h) Fin.val := by
  refine ⟨fun i => Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt),
    fun _ _ _ => rfl,fun _ i => h₂ i,fun _ _ => rfl⟩

theorem zero_hyp (h : ∀ i, (G i).IsSymm) (h₂ : ∀ i, ((G i)^2).trace = (n:ℝ))
    (h₄ : ∀ i, ((G i)^4).trace ≤ C*n) (hC : 1 ≤ C) (p J : ℕ) (x : Fin (J+1) × Fin m) :
    Diag.Hyp (4^J) C ((log n)^(0:ℝ)) (zeroArray p J h x) := by
  have h₀ := zero_le_one.trans hC
  constructor
  · simpa only [zeroArray,Fintype.card_fin] using h₂ x.2
  · simpa only [zeroArray,Fintype.card_fin] using h₄ x.2
  · exact h₀
  · simpa [zeroArray] using h₀
  · simpa [zeroArray] using h₀
  · simpa [zeroArray] using h₀
  · simp only [Coordinate.level,zeroArray,signal,zero_mul,abs_zero,rpow_zero]
    positivity
  · intro k _
    simp only [zeroArray,throughOrder]
    split
    · simpa only [abs_one] using hC
    · simpa only [abs_zero] using h₀

theorem residual_matched (m : ℕ) (hT : Tendsto T atTop atTop)
    (ht : ∀ᶠ n in atTop, T n ≤ log n / 6) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ {p : ℕ} [NeZero p], Diag.Aspect (Fin n) (Fin p) C →
      ∀ (G : Fin m → Path.Mat n), (∀ i, (G i).IsSymm) →
      (∀ i, ((G i)^2).trace = (n:ℝ)) → (∀ i, ((G i)^4).trace ≤ C*n) →
      Matched m (boundaryHorizon (T n)) (blocks (Fin m) n (Fin p)) (residual G) m δ := by
  filter_upwards [matched_prefixes m hT ht hC (le_refl 0) hδ] with n hn
  intro p _ ha G hs h₂ h₄
  let J := boundaryHorizon (T n)
  have hp := (hn (zeroArray p J hs) ha (zero_hyp hs h₂ h₄ hC p J)
    (zero_prefix hs h₂ p J)).2
  refine hp.push (MeasurePreserving.id _) (residual_meas G) ?_
  intro i hi z
  change pad (J := J) (fun j => residual G j z) i = residual G i z
  exact pad_eq (fun k => residual G k z) hi

theorem residual_upper (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (ht : ∀ᶠ n in atTop, T n ≤ log n / 6) (hC : 1 ≤ C)
    {α ε : ℝ} (hα : 0 < α) (hα' : α < 1) (c D : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {p : ℕ} [NeZero p], Diag.Aspect (Fin n) (Fin p) C →
      ∀ (G : Fin m → Path.Mat n), (∀ i, (G i).IsSymm) →
      (∀ i, ((G i)^2).trace = (n:ℝ)) → (∀ i, ((G i)^4).trace ≤ C*n) →
      |(blocks (Fin m) n (Fin p)).real (near (upperSplit α c (T n)) (boundaryHorizon (T n))
        (D * log (1+T n)) (residual G)) - (2 / π) * arcsin √α| < ε := by
  filter_upwards [residual_matched m hT ht hC (half_pos hε),
    upper_uniform.{0} hm hT hα hα' c D (Nat.cast_nonneg m) hε] with n hn hu
  intro p _ ha G hs h₂ h₄
  exact hu _ _ (hn ha G hs h₂ h₄)

end GraphClustering.SearchLimit
end
