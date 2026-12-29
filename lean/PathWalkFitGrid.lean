module

public import PathWalkFitCandidates
public import PathExpansionEvent

/-! Retain the range of the same histogram fit in the change of measure.
This permits the final statement to use a probability law on the graph,
labels, posterior indices and loadings. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open MeasureTheory Filter Real Degree LocalLaw PairTest Finset

variable {ℓ n : ℕ} {δ R : ℝ}

def FitGrid (S : Set (Param ℓ)) (A : ℕ) (fit : ℕ → (Fin (2*ℓ) → ℝ) → Param ℓ) : Prop :=
  ∀ n : ℕ, 0 < n → Measurable (fit n) ∧ ∃ T : Finset (Param ℓ),
    T.card ≤ A * n ^ (2 * ℓ - 1) ∧ (∀ θ ∈ T, θ ∈ S) ∧ (∀ z, fit n z ∈ T)

theorem FitGrid.mem {S : Set (Param ℓ)} {A : ℕ} {fit : ℕ → (Fin (2*ℓ) → ℝ) → Param ℓ}
    (h : FitGrid S A fit) (hn : 0 < n) (z : Fin (2*ℓ) → ℝ) : fit n z ∈ S := by
  obtain ⟨_,T,_,hT,hz⟩ := h n hn
  exact hT _ (hz z)

def withLoadings (Q : Fin ℓ → Measure ℝ) : Conditional ℓ n (Vertex n ℓ) :=
  fun x g h => (loadingLaw Q x).map (fun b => ((x,g,h),b))

instance withLoadings_prob (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) :
    IsProbabilityMeasure (withLoadings Q x g h) := by
  constructor
  rw [withLoadings, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

def walkLaw (P : Population ℓ) (θ : Graph n → Param ℓ) : Measure (Vertex n ℓ) :=
  Path.experiment (fittedMass P.η P.τ θ) (withLoadings P.b)

variable [NeZero ℓ] {P : Population ℓ} {θ : Graph n → Param ℓ}

theorem walkMass_nonneg (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hθ : ∀ g, InBox δ R (θ g)) (hn : 4 * R^2 / δ ≤ n)
    (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) :
    0 ≤ fittedMass P.η P.τ θ x g h :=
  mul_nonneg (weight_nonneg hδ hη P.interaction.le hn (x,g))
    (prod_nonneg fun _ _ => (posterior_pos hδ (hθ g) _ _).le)

theorem walkLaw_prob (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hθ : ∀ g, InBox δ R (θ g)) (hn : 4 * R^2 / δ ≤ n) :
    IsProbabilityMeasure (walkLaw P θ) := by
  apply experiment_probability (walkMass_nonneg hδ hη hθ hn)
  rw [← jointMass_total (n := n) hδ hη P.τ]
  refine sum_congr rfl fun x _ => sum_congr rfl fun g _ => ?_
  rw [jointMass_marginal hδ hη]
  unfold fittedMass
  rw [← mul_sum, product_total (w := fun i => posterior (θ g) (Degree.degree g i))
    (fun i => posterior_sum hδ (hθ g) _), mul_one]
  rfl

theorem walkLaw_real (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hθ : ∀ g, InBox δ R (θ g)) (hn : 4 * R^2 / δ ≤ n)
    {E : Set (Vertex n ℓ)} (hE : MeasurableSet E) :
    (walkLaw P θ).real E =
      Expect (fittedMass P.η P.τ θ) (fun x g h =>
        (loadingLaw P.b x).real {b | ((x,g,h),b) ∈ E}) := by
  rw [walkLaw, experiment_real (walkMass_nonneg hδ hη hθ hn)]
  unfold Expect
  refine sum_congr rfl fun x _ => sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
  simp only [withLoadings, Measure.real]
  rw [Measure.map_apply (by fun_prop) hE]
  rfl

/-- Same transfer as in the finite-grid proof, retaining the actual grid
and the accuracy bound for the very same estimator. -/
theorem walk_grid_transfer {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧ FitGrid S A fit ∧
      ∀ t M : ℝ, t < 1 → 0 < M → ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ t → ∀ (η : Param ℓ), η ∈ S →
      let f := fun g : Graph n => fit n (histogram ℓ g)
      graphAvg η τ (fun g => if C * √(log n / n) < paramDistance (f g) η
        then 1 else 0) ≤ C * (n : ℝ)^(-M) ∧
      ∀ F : Param ℓ → JointTest ℓ n, (∀ θ ∈ S, ∀ x g h, F θ x g h ∈ Set.Icc (0 : ℝ) 1) →
      (∀ θ ∈ S, paramDistance θ η ≤ C * √(log n / n) →
        Expect (jointMass θ τ) (F θ) ≤ 95 * (n : ℝ) ^ (-H)) →
      Expect (fittedMass η τ f) (fun x g h => F (f g) x g h) ≤
        (C + A * √95) * (n : ℝ) ^ (-M) := by
  obtain ⟨A,fit,hA,hgrid,hfit⟩ := degree_fit hδ hR hbox hsub
  refine ⟨A,fit,hA,hgrid,fun t M ht hM => ?_⟩
  obtain ⟨C,hC,hCfit⟩ := hfit M hM
  obtain ⟨k,hk,hkfit⟩ := grid_density_uniform ℓ hδ (hδ.trans_le hR) t ht C
  let d := 2 * ℓ - 1
  let H := k + 2 * (M + d)
  refine ⟨C,H,hC,by unfold H; positivity,?_⟩
  filter_upwards [hCfit, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 * R ^ 2 / δ))] with n htail hn hn'
  intro τ hτ η hη f
  have ht' := hτ.trans ht.le
  have htail' := htail η τ hη ht'
  refine ⟨htail', ?_⟩
  intro F hF hfixed
  obtain ⟨_, T, hcard, hT, hmem⟩ := hgrid n hn
  let T' := T.filter (fun θ => paramDistance θ η ≤ C * √(log n / n))
  have hsize : (T'.card : ℝ) ≤ A * (n : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (card_filter_le _ _).trans hcard
  let G := fun θ => posteriorTest θ (F θ)
  have hG θ hθ := posteriorTest_bounds hδ (hsub θ hθ) _ (hF θ hθ)
  have hη' := hsub _ hη
  rw [fitted_expect]
  refine (fit_union hδ hη' ht' hn' G f T
    (fun θ hθ => hG _ (hT _ hθ)) (fun _ => hmem _) (C * √(log n / n))).trans ?_
  refine le_trans ?_ (grid_rate (n := n) (a := C) (H := H) (M := M) (k := k)
    (by exact_mod_cast hn) (by positivity) (by norm_num : (0:ℝ) ≤ 95) hsize le_rfl)
  apply add_le_add htail'
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro ξ hξ
  obtain ⟨hξT, hd⟩ := mem_filter.mp hξ
  have hξS := hT ξ hξT
  have hξ' := hsub _ hξS
  have hdist : dist η ξ ≤ C * √(log n / n) := by
    rw [dist_comm]
    exact (paramDistance_bounds ξ η).1.trans hd
  obtain ⟨hchange, hmoment⟩ := hkfit τ hτ n η ξ hn hn' hη' hξ' hdist
  apply Real.le_sqrt_of_sq_le
  apply (law_transfer hδ hξ' ht' hn' (G ξ) (hG ξ hξS) (hchange _)).trans
  have hnn : 0 ≤ law (n := n) ξ τ (fun x g => density η ξ τ x g ^ 2) := by
    rw [law_sum]
    exact sum_nonneg fun y _ => mul_nonneg (weight_nonneg hδ hξ' ht' hn' y) (sq_nonneg _)
  exact mul_le_mul ((fixed_expect ξ τ (F ξ)).trans_le (hfixed ξ hξS hd)) hmoment hnn
    (by positivity)

end GraphClustering.Path.Basis
end
