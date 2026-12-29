module

public import ProbeGaussian

/-! A residual Gaussian law stated by integration against the full history.
The unobserved block can be resampled on its two unqueried subspaces. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {I J : Type} [Fintype I] [Fintype J]

variable {Ω S T : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
variable {μ : Measure Ω} {Z : Ω → Mat I J} {H : Ω → S}
variable {D : S → Prop} {A : S → Set (V I)} {B : S → Set (V J)}

def Agree (a : Set (V I)) (b : Set (V J)) (M N : Mat I J) : Prop :=
  ∀ x ∈ a, ∀ y ∈ b, ⟪M y,x⟫ = ⟪N y,x⟫

def Fresh (μ : Measure Ω) (Z : Ω → Mat I J) (H : Ω → S) (D : S → Prop)
    (A : S → Set (V I)) (B : S → Set (V J)) : Prop :=
  ∀ f : S → Mat I J → ℝ≥0∞, Measurable (Function.uncurry f) →
    (∀ s, D s → ∀ M N, Agree (A s) (B s) M N → f s M = f s N) →
    (∫⁻ ω, f (H ω) (Z ω) ∂μ) = ∫⁻ ω, ∫⁻ M, f (H ω) M ∂noise I J ∂μ

theorem fresh_start (s : S) :
    Fresh (noise I J) id (fun _ => s) D A B := by
  intro f _ _
  simp

theorem fresh_random_start (μ : Measure S) :
    Fresh (μ.prod (noise I J)) Prod.snd Prod.fst D A B := by
  intro f hf _
  have h : Measurable (fun p : S × Mat I J => ∫⁻ M, f p.1 M ∂noise I J) :=
    hf.lintegral_prod_right.comp measurable_fst
  change Measurable (fun z : S × Mat I J => f z.1 z.2) at hf
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ h.aemeasurable]
  simp

theorem Fresh.transpose (h : Fresh μ Z H D A B) :
    Fresh μ (fun ω => adjoint (Z ω)) H D B A := by
  intro f hf hi
  let g := fun s (M : Mat I J) => f s (adjoint M)
  have hg : Measurable (Function.uncurry g) :=
    hf.comp (measurable_fst.prodMk (adjoint.continuous.measurable.comp measurable_snd))
  have hh : ∀ s, D s → ∀ M N, Agree (A s) (B s) M N → g s M = g s N := by
    intro s hs M N he
    apply hi s hs
    intro y hy x hx
    rw [adjoint_inner_left, adjoint_inner_left, real_inner_comm, he x hx y hy, real_inner_comm]
  refine (h g hg hh).trans ?_
  refine lintegral_congr fun ω => ?_
  have hm : Measurable (f (H ω)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [← noise_transpose (I := I) (J := J),lintegral_map hm adjoint.continuous.measurable]

/-- The readout only uses the column through the unqueried left subspace. -/
structure Read (D : S → Prop) (A : S → Set (V I)) (B : S → Set (V J))
    (q : S → V J) (step : S → V I → T) : Prop where
  direction : Measurable q
  readout : Measurable (Function.uncurry step)
  unit : ∀ s, D s → ‖q s‖ = 1
  available : ∀ s, D s → q s ∈ B s
  proj : ∀ s, D s → ∀ x y, (∀ u ∈ A s, ⟪x,u⟫ = ⟪y,u⟫) → step s x = step s y

variable {q : S → V J} {step : S → V I → T}

theorem Fresh.expose (h : Fresh μ Z H D A B) (hr : Read D A B q step) (hd : ∀ ω, D (H ω))
    (f : T → Mat I J → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (hi : ∀ s, D s → ∀ x M N, Agree (A s) (B s ∩ {v | ⟪q s,v⟫ = 0}) M N →
      f (step s x) M = f (step s x) N) :
    (∫⁻ ω, f (step (H ω) (Z ω (q (H ω)))) (Z ω) ∂μ) =
      ∫⁻ ω, ∫⁻ x, ∫⁻ M, f (step (H ω) x) M ∂noise I J ∂stdGaussian (V I) ∂μ := by
  let g := fun s (M : Mat I J) => f (step s (M (q s))) M
  have ha : Measurable (fun p : S × Mat I J => p.2 (q p.1)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      (measurable_snd.prodMk (hr.direction.comp measurable_fst))
  have hg : Measurable (Function.uncurry g) :=
    hf.comp ((hr.readout.comp (measurable_fst.prodMk ha)).prodMk measurable_snd)
  have hh : ∀ s, D s → ∀ M N, Agree (A s) (B s) M N → g s M = g s N := by
    intro s hs M N he
    have e := hr.proj s hs (M (q s)) (N (q s)) (fun x hx => he x hx _ (hr.available s hs))
    unfold g
    rw [e]
    exact hi s hs _ _ _ (fun x hx y hy => he x hx y hy.1)
  refine (h g hg hh).trans (lintegral_congr fun ω => ?_)
  refine fresh_col (q (H ω)) (hr.unit _ (hd ω)) (fun x M => f (step (H ω) x) M) ?_ ?_
  · exact hf.comp ((hr.readout.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)
  · intro x M
    refine hi _ (hd ω) x _ _ ?_
    intro u _ v hv
    rw [sub_apply,rankOne_apply,show ⟪q (H ω),v⟫ = 0 from hv.2,zero_smul,sub_zero]

theorem Fresh.query (h : Fresh μ Z H D A B) (hr : Read D A B q step) (hd : ∀ ω, D (H ω))
    (f : T → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (step (H ω) (Z ω (q (H ω)))) ∂μ) =
      ∫⁻ ω, ∫⁻ x, f (step (H ω) x) ∂stdGaussian (V I) ∂μ := by
  simpa using h.expose hr hd (fun t _ => f t) (hf.comp measurable_fst) (by intros; rfl)

theorem Fresh.next (h : Fresh μ Z H D A B) (hr : Read D A B q step) (hd : ∀ ω, D (H ω))
    {D' : T → Prop} (hD : ∀ s, D s → ∀ x, D' (step s x))
    {A' : T → Set (V I)} {B' : T → Set (V J)}
    (hA : ∀ s, D s → ∀ x, A' (step s x) ⊆ A s)
    (hB : ∀ s, D s → ∀ x, B' (step s x) ⊆ B s ∩ {v | ⟪q s,v⟫ = 0}) :
    Fresh μ Z (fun ω => step (H ω) (Z ω (q (H ω)))) D' A' B' := by
  intro f hf hi
  refine (h.expose hr hd f hf ?_).trans (h.query hr hd _ hf.lintegral_prod_right).symm
  intro s hs x M N he
  exact hi _ (hD s hs x) M N (fun u hu v hv => he u (hA s hs x hu) v (hB s hs x hv))

end GraphClustering.Probe
end
