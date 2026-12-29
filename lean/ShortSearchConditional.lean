module

public import ShortSearchOutput

/-! Conditional bounds at the boundary, using one event for every candidate
and every tolerance. The actual path matrices have nonnegative mixed traces. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open Degree LocalLaw Inference CandidateNet Replicate GraphInputs GraphSearch

variable {ℓ m n p : ℕ} [NeZero ℓ] [NeZero m] {F : Classes ℓ}
variable {P : Population ℓ} {B₁ B₂ C D K r b : ℝ} {g : Cube.Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}

theorem mixed (S : Setup F B₁) (B₂ K : ℝ) (g : Cube.Given) :
    ∀ᶠ n : ℕ in atTop, ∀ {p : ℕ} (P : Population ℓ) (C : ℝ)
      (vs : Fin m → PairTest.Vertex n ℓ) (ws : Fin m → Fin p → ℝ),
      Quality S n P (fitFirst F (context vs)) g C 1 →
      ∀ h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) 1 K,
      ∀ i j : Item (stop (Cube.dimension ℓ g) n) (plan S g h).entries, ∀ r,
        0 ≤ Path.innerTrace (data (plan S g h) _ i r).H (data (plan S g h) _ j r).H := by
  have hδ := half_pos F.positive
  have hR := (half_le_self F.positive.le).trans
    ((limits F).1.trans (le_add_of_nonneg_right zero_le_one))
  have ht := (half_le_self F.weak_pos.le).trans (limits F).2.1.le
  obtain ⟨b,hb,hmin⟩ := (profile_geometry (ℓ := ℓ) hδ hR (half_pos F.weak_pos)
    ht F.strong_lt S.upper).2
  have he : Tendsto (fun n => K * Path.scale n) atTop (𝓝 0) := by
    simpa using Replicate.scale_zero.const_mul K
  filter_upwards [he.eventually_le_const hb, stop_eventually (Cube.dimension ℓ g),
    eventually_gt_atTop 0] with n hn hstop hN
  intro p P C vs ws hq h i j r
  have hl := hstop.2.2.1.trans (last_search hN hstop.1)
  have hv (u : Item (stop (Cube.dimension ℓ g) n) (plan S g h).entries) :=
    plan_usable hq h (Icc_subset_Icc_right hl (level_mem u)) (entry_mem u)
  have hp := hmin _ hq.box _ _ (hv i).toAdmissible (hv j).toAdmissible
  rw [← image_inner hδ hq.box hq.box S.upper (hv i).toAdmissible (hv j).toAdmissible] at hp
  have hm := (h r).mixed (entry i) _ (entry j) _ (.inr ⟨rfl,hv i⟩) (.inr ⟨rfl,hv j⟩)
  have hd (u : Item (stop (Cube.dimension ℓ g) n) (plan S g h).entries) :
      (data (plan S g h) _ u r).H = H F B₂ (vs r) (entry u) := by
    change (allData h (entry u) r).H = _
    rw [allData, dite_eq_left (hv u)]
    rfl
  rw [hd,hd]
  linarith only [hn,hp,(abs_le.mp hm).1]

theorem certain_window : Window (fun _ => 1) 1 := by
  refine ⟨tendsto_const_nhds, .of_forall fun n => ?_⟩
  rw [sub_self,max_self]
  positivity

variable (hP : P ∈ F.atLevel 1)
variable (hq : Quality S n P (fitFirst F (context vs)) g C 1)
variable (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) 1 K)
variable (hl : stop (Cube.dimension ℓ g) n ≤ Cycle.searchHorizon n)

include hP hq h hl in
theorem selection (y : ArrayData m n p) :
    winner S B₂ g (supplied g P) (context vs,y) = none ∨
    ∃ j e, winner S B₂ g (supplied g P) (context vs,y) = some (j,e) ∧
      j ≤ Cycle.searchHorizon n ∧
      e ∈ S.net n (fitFirst F (context vs)) g (supplied g P) j ∧
      distance S B₂ g P (context vs,y) =
        CandidateNet.gap P.η P.triple (fitFirst F (context vs)) e := by
  let s := plan S g h
  rcases chosen (score m s.score) (MatrixSearch.General.grid (stop (Cube.dimension ℓ g) n)
    s.entries) y with hnone | ⟨⟨j,e⟩,he,hsel⟩
  · exact .inl (congrArg Prod.snd hnone)
  obtain ⟨hj,hmem⟩ := MatrixSearch.General.mem_grid.mp he
  have hj' := Icc_subset_Icc_right hl hj
  have hw : winner S B₂ g (supplied g P) (context vs,y) = some (j,e) :=
    congrArg Prod.snd hsel
  have hv := plan_usable hq h hj' hmem
  have ha : e ∈ S.net n (fitFirst F (context vs)) g (supplied g P) j := by
    rw [← plan_entries hq h hj']
    exact hmem
  refine .inr ⟨j,e,hw,(mem_Icc.mp hj').2,ha,?_⟩
  rw [distance,profile,hw,Option.elim_some,norm_sub_rev]
  exact image_gap (half_pos F.positive) (original F hP).box hq.box S.upper
    (true_valid S hP).toAdmissible hv.toAdmissible

include hP hq h hl in
theorem distance_eq (y : ArrayData m n p) :
    distance S B₂ g P (context vs,y) =
      (winner S B₂ g (supplied g P) (context vs,y)).elim 1 (fun i =>
        CandidateNet.gap P.η P.triple (fitFirst F (context vs)) i.2) := by
  rcases selection hP hq h hl y with hw | ⟨j,e,hw,_,_,hd⟩
  · rw [distance,profile,hw,Option.elim_none,zero_sub,norm_neg,true_unit S hP]
    rfl
  rw [hw,Option.elim_some]
  exact hd

include hP hq h hl in
theorem accuracy (hD : 1 ≤ D) (hD' : S.targetRate C ≤ D) (y : ArrayData m n p) :
    |estimate S B₂ g (supplied g P) (context vs,y) - P.covariance| ≤
      D * (distance S B₂ g P (context vs,y) + noise n) := by
  refine (clip_error _ _ (covariance_le P)).trans ?_
  rcases selection hP hq h hl y with hw | ⟨j,e,hw,hj,he,hd⟩
  · rw [distance_eq hP hq h hl,hw,Option.elim_none,zero_sub,abs_neg]
    exact (covariance_le P).trans (one_le_mul_of_one_le_of_one_le hD
      (le_add_of_nonneg_right (sqrt_nonneg _)))
  rw [hw,Option.elim_some,hd]
  exact (hq.target j hj e he).trans
    (mul_le_mul_of_nonneg_right hD' (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))

theorem graph_bound (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given)
    (hm : m = 2 * Cube.dimension ℓ g) (C : ℝ) (hK : 1 ≤ K) :
    ∃ D ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ {p : ℕ} [NeZero p] (P : Population ℓ), P ∈ F.atLevel 1 →
      ∀ (vs : Fin m → PairTest.Vertex n ℓ) (ws : Fin m → Fin p → ℝ),
        Quality S n P (fitFirst F (context vs)) g C 1 →
        (∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) 1 K) →
        ∀ r : ℝ, 0 < r → r ≤ 1 → (Cycle.ScaleData.law m n p).real
          (GraphSearch.observe P.ν vs ws ⁻¹' deviation S B₂ g P r) ≤
            D * (1 + log (1/r)) / √(clock 1 n) := by
  obtain ⟨D,hD,hc⟩ := conditional (NeZero.pos m) hm hK (factor_lower S g)
  refine ⟨D,hD,?_⟩
  filter_upwards [hc,mixed (m := m) S B₂ K g,window_bounds S C hK zero_lt_one certain_window,
    stop_eventually (Cube.dimension ℓ g)] with n hno hmixed hw ht
  intro p _ P hP vs ws hq h r hr hr'
  have hl := ht.2.2.1.trans (last_search hw.positive ht.1)
  have he := hno (plan_verified hw hP hq h) (hmixed P C vs ws hq h) r hr hr'
  have heq : GraphSearch.observe P.ν vs ws ⁻¹' deviation S B₂ g P r =
      error (plan S g h) (stop (Cube.dimension ℓ g) n) r := by
    ext z
    change r < distance S B₂ g P (context vs, features P.ν vs ws z) ↔ _
    rw [distance_eq hP hq h hl]
    rfl
  rw [heq]
  exact he

end GraphClustering.ShortSearch
end
