module

public import LikelihoodOriginalDensity
public import LikelihoodOriginalChoice
public import PressureOriginalRetained

/-! Original pressure argument for the angular likelihood. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood.Original

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}



variable {ε J C : ℝ} {A : Set (Vertex n ℓ)}

def Strong [NeZero ℓ] (h : Range P δ T) (A U : Set (Vertex n ℓ)) (ε J b : ℝ) (p : ℕ) :=
  Guarantee h A U ε (sizeCost δ T b ε) p ∧
    ∀ u ∈ U, Pressure.Original.Emp P u (J/√n) ∧ ∀ i, u.2 i ∈ Set.Icc (0:ℝ) 2

theorem enlarge [NeZero ℓ] {h : Range P δ T} (hu : Strong h A U ε J b p)
    (hc : sizeCost δ T b ε ≤ C) : Guarantee h A U ε C p := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hu.1
  exact ⟨h₁,h₂,h₃,h₄,h₅,fun _ ha => (h₆ _ ha).trans
    (div_le_div_of_nonneg_right hc (sqrt_nonneg _)),h₇,h₈⟩

theorem uniform (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) (he : 0 < ε) (he' : ε < 1) :
    ∃ J C : ℝ, 0 < J ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b → ∀ ℓ, ∀ [NeZero ℓ],
      (∀ (P : Population ℓ) (h : Range P δ T) (A : Set (Vertex n ℓ)), MeasurableSet A →
        Empirical.law P n Aᶜ ≤ ENNReal.ofReal (ε/6) →
        Guarantee h A (originalChosen P δ T ε J A) ε C p) ∧
      (∀ (P Q : Population ℓ) (_h : Partners P Q δ T) (A B : Set (Vertex n ℓ)),
        MeasurableSet A → Empirical.law P n Aᶜ ≤ ENNReal.ofReal (ε/6) →
        MeasurableSet B → Empirical.law Q n Bᶜ ≤ ENNReal.ofReal (ε/6) →
        Comparison P Q (originalChosen P δ T ε J A) (originalChosen Q δ T ε J B)
          (radius ε) C (δ/4) p) := by
  obtain ⟨J,hJ,hchoice⟩ := original_choice hd ht hb he he'
  let K := tolerance δ T ε
  have hk := tolerance_pos δ T he
  obtain ⟨A,hW,ha,hw,hu⟩ := Pressure.Original.retained_uniform hd ht
    (show 0 < T+1 by positivity) hJ.le hk
  let C := max (sizeCost δ T b ε)
    (max (4*exp 3 * cost δ T K A) (3*(b*radius ε)+8*hW))
  have hC : sizeCost δ T b ε ≤ C := le_max_left _ _
  refine ⟨J,C,hJ,(sizeCost_pos hd ht hb he he').trans_le hC,?_⟩
  filter_upwards [hu,hchoice,eventually_size hd ht hb hk (radius_pos he he')] with n hn hc hs
  intro p hp ℓ _
  have s := hs p hp
  refine ⟨fun P h B hm he₁ => enlarge (hc p hp ℓ P h B hm he₁) hC,?_⟩
  intro P Q h B D hm he₁ hm' he₂
  obtain ⟨hU,hE⟩ := hc p hp ℓ P h.left B hm he₁
  have hV := (hc p hp ℓ Q h.right D hm' he₂).1
  have hu' := hU.restricted
  have hv' := hV.restricted
  refine ⟨pair_bounds s h hu' hv' ha hw ?_ (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _)),base_same h.same n p,
    fun _ _ hf hg => base_product P Q hu'.measurable hv'.measurable _ hf hg ?_⟩
  · intro β u hmem heven
    exact hn h (s.rows.ready h) heven (s.rows.window h.left (hu'.good _ hmem))
      (hE u hmem).1 (hE u hmem).2
  · have := s.radial.three
    omega

end GraphClustering.Likelihood.Original
end
