module

public import LikelihoodPaperDensity

/-! The angular likelihood with separate central and distant fields. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood.Paper

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}



open GraphClustering.Likelihood.Original
variable {A C D q r J ε : ℝ}


/-- A common comparison at every angle. The two rates are fixed before
the error probability and the empirical tolerance. -/
def AngularEstimate (δ T b q r : ℝ) :=
  ∀ {K H J : ℝ}, 0 < K → 0 < H → 0 ≤ J →
    ∃ A D : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {p ℓ : ℕ} [NeZero ℓ] {P Q : Population ℓ} {U : Set (Vertex n ℓ)},
      Side n p b → Size δ T K b H n p → ∀ h : Partners P Q δ T,
      level P ≤ 1+r/(2*b) → Restricted h.left K U →
      (∀ u ∈ U, Pressure.Original.Emp P u (J/√n) ∧ ∀ i, u.2 i ∈ Set.Icc (0:ℝ) 2) →
      Sliced P Q U δ K H A D q p

/-- The upper slack is arbitrary provided it tends to zero. -/
def NearCritical (s : ℕ → ℝ) := ∀ x : ℝ, 0 < x → ∀ᶠ n in atTop, s n ≤ x

theorem near_of_tendsto {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) : NearCritical s :=
  fun _ hx => hs.eventually (ge_mem_nhds hx)

variable {σ : ℕ → ℝ}
theorem uniform (hr : 0 < r) (hsig : NearCritical σ) (hu : AngularEstimate δ T b q r)
    (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) (he : 0 < ε) (he' : ε < 1) :
    ∃ J C : ℝ, 0 < J ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b → ∀ ℓ, ∀ [NeZero ℓ],
      (∀ (P : Population ℓ) (h : Range P δ T) (A : Set (Vertex n ℓ)), MeasurableSet A →
        Empirical.law P n Aᶜ ≤ ENNReal.ofReal (ε/6) →
        Guarantee h A (originalChosen P δ T ε J A) ε C p) ∧
      (∀ (P Q : Population ℓ) (_h : Partners P Q δ T) (A B : Set (Vertex n ℓ)),
        level P ≤ 1+σ n → MeasurableSet A → Empirical.law P n Aᶜ ≤ ENNReal.ofReal (ε/6) →
        MeasurableSet B → Empirical.law Q n Bᶜ ≤ ENNReal.ofReal (ε/6) →
        Comparison P Q (originalChosen P δ T ε J A) (originalChosen Q δ T ε J B)
          (radius ε) C q p) := by
  obtain ⟨J,hJ,hchoice⟩ := original_choice hd ht hb he he'
  let K := tolerance δ T ε
  have hk := tolerance_pos δ T he
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨A,D,ha,hbound⟩ := hu hk (radius_pos he he') hJ.le
  let C := max (sizeCost δ T b ε)
    (max (4*exp 3*ratioCost δ (cap δ T) K (T+1)^2*(A+1)) D)
  have hC : sizeCost δ T b ε ≤ C := le_max_left _ _
  refine ⟨J,C,hJ,(sizeCost_pos hd ht hb he he').trans_le hC,?_⟩
  filter_upwards [hbound,hchoice,eventually_size hd ht hb hk (radius_pos he he'),
    hsig (r/(2*b)) (by positivity)] with n hn hc hs hlevel
  intro p hp ℓ _
  have s := hs p hp
  refine ⟨fun P h B hm he₁ => enlarge (hc p hp ℓ P h B hm he₁) hC,?_⟩
  intro P Q h B M hl hm he₁ hm' he₂
  obtain ⟨hU,hE⟩ := hc p hp ℓ P h.left B hm he₁
  have hV := (hc p hp ℓ Q h.right M hm' he₂).1
  have hu' := hU.restricted
  have hv' := hV.restricted
  have hx := hn hp s h (hl.trans (add_le_add le_rfl hlevel)) hu' hE
  refine ⟨pair_bounds s h hu' hv' ha (le_max_of_le_right (le_max_right _ _))
    (le_max_of_le_right (le_max_left _ _)) hx,base_same h.same n p,
    fun _ _ hf hg => base_product P Q hu'.measurable hv'.measurable _ hf hg ?_⟩
  have := s.radial.three
  omega

end GraphClustering.Likelihood.Paper
end
