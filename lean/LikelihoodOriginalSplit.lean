module

public import LikelihoodOriginalDensity
public import PressureOriginalRetained
public import PressureOriginalCombine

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



open GraphClustering.Pressure.Original GraphClustering.PairCount

/-- The two angular contributions of Step 6 before multiplying by the
graph ratio and the constant in the spherical density. The sign tolerance
can be chosen large enough to cover the aspect ratio as well. -/
theorem split_angle {J : ℝ} (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) (hh : 0 < H)
    (hj : 0 ≤ J) (hk : 4*b ≤ K/√δ) :
    ∃ A C q r : ℝ, 0 < A ∧ 0 < C ∧ 0 < q ∧ 0 < r ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {p ℓ : ℕ} [NeZero ℓ] {P Q : Population ℓ} {U : Set (Vertex n ℓ)}
      {w v : E p} {y : ℝ}, Side n p b → Size δ T K b H n p →
      ∀ h : Partners P Q δ T, level P ≤ 1+r/(2*b) →
      Restricted h.left K U →
      (∀ u ∈ U, Emp P u (J/√n) ∧ ∀ i, u.2 i ∈ Set.Icc (0:ℝ) 2) →
      Three.Radial H w → Three.Radial H v → scaled w v = y → y ∈ band p →
      ∃ D : ℝ≥0∞, PostCap P Q U δ K (beta P Q n w v) D ∧
        ex (decay p y) * D ≤ ENNReal.ofReal
          (A * exp (3 + Angular.exponent (level P) (gap P Q) C q n p y) +
            exp (3 + (-q*n))) := by
  have hb' := zero_lt_one.trans_le hb
  have hk' : 0 < K/√δ := lt_of_lt_of_le (by positivity) hk
  let d := uniformRate δ T (max 1 (artanh (1-δ)))
  let W := lossScale (fieldCost δ J) d
  have hw : 0 ≤ W := lossScale_nonneg (fieldCost_nonneg hd hj) _
  obtain ⟨A,r,hA,hr,hu⟩ := postMean_split hd hk' (show 0 < T+1 by positivity)
    (uniformRate_pos hd ht (max 1 (artanh (1-δ)))) (half_pos (coefficientMin_pos hd ht))
    (fieldCost_nonneg hd hj)
  let q := min (δ/4) (r/2)
  let C := 3*(b*H)+8*W
  refine ⟨A,C,q,r,hA,by unfold C; positivity,by unfold q; positivity,hr,?_⟩
  filter_upwards [hu,decay_both hd hw hb hh hr] with n hn hboth
  intro p ℓ _ P Q U w v y hs s h hl hU hE hw₁ hv he hy
  let β := beta P Q n w v
  let F := n*prodS P Q*β^2/2 + W*(n*β^2)/√n
  let X := (p:ℝ)*(y/√p)^4/8-r*n
  refine ⟨ENNReal.ofReal (exp F * (A + exp X)),?_,?_⟩
  · intro u hm hdg
    have hready := s.rows.ready h
    obtain ⟨δ₀,hδ₀,hX⟩ := h.left.box
    obtain ⟨hl₁,hl₂,_,_,hg,hsg⟩ := s.rows.window h.left (hU.good _ hm)
    obtain ⟨b₀,g,hcut,hc⟩ := Pressure.choose_cut hready.toPairParams hready.self β
    have hp := (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)
      (by positivity : 0 < 4*b) hk).trans (cols_bound s)
    have hβ := beta_bound s h hw₁ hv
    rw [he] at hβ
    refine hn hready.toPairParams hδ₀ hX h.left.admissible hg hsg hl₁ hl₂
      (pairs_eq hdg) hcut hc hp (hβ.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _)))
      (population_law h) (population_rate h _) ?_
    exact integrated_point h (hE u hm).1 (hE u hm).2 hj s.radial.hn hcut.1
  · obtain ⟨h₁,h₂⟩ := hboth hs h hl hy (le_refl C) (min_le_left _ _) (min_le_right _ _)
    have hf : F ≤ gain P Q δ W b H n y := he ▸ gain_bound s h hw₁ hv hw
    unfold ex
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← mul_assoc,← exp_add,mul_add,
      mul_comm _ A,← exp_add]
    apply ENNReal.ofReal_le_ofReal
    refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA.le)
      (exp_le_exp.mpr ?_)
    · exact (add_le_add le_rfl hf).trans h₁
    · exact (add_le_add (add_le_add le_rfl hf) (le_refl X)).trans h₂

end GraphClustering.Likelihood.Original
end
