module

public import LikelihoodOriginalUniform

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

/-- A bound uniform in both radii at each normalized angle. -/
def Sliced (P Q : Population ℓ) (U : Set (Vertex n ℓ)) (δ K H A D q : ℝ) (p : ℕ) :=
  ∀ y ∈ band p, ∃ R : ℝ≥0∞, 0 < R ∧
    (∀ w v : E p, Three.Radial H w → Three.Radial H v → scaled w v = y →
      PostCap P Q U δ K (beta P Q n w v) R) ∧
    ex (decay p y) * R ≤ ENNReal.ofReal
      (A * exp (3 + Angular.exponent (level P) (gap P Q) D q n p y) +
        exp (3 + (-q*n)))

theorem transfer {x z : ℝ} (ha : 0 < A) (hz : 0 ≤ z) (hd : D ≤ C)
    (hc : 4 * exp 3 * z * (A+1) ≤ C) :
    4 * ENNReal.ofReal z *
      ENNReal.ofReal (A * exp (3 + Angular.exponent x r D q n p y) +
        exp (3 + (-q*n))) ≤ envelope x r C q n p y := by
  have hmono : Angular.exponent x r D q n p y ≤ Angular.exponent x r C q n p y := by
    unfold Angular.exponent
    gcongr
  unfold envelope ex
  rw [← ENNReal.ofReal_ofNat (n := 4),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ← ENNReal.ofReal_mul (le_trans (by positivity) hc)]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_add 3,exp_add 3]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  have he := exp_le_exp.mpr hmono
  calc
    _ ≤ 4*z*(A*(exp 3*exp (Angular.exponent x r C q n p y))+exp 3*exp (-q*n)) := by
      gcongr
    _ ≤ _ := by
      have hp : 0 ≤ 4*z*exp 3*(exp (Angular.exponent x r C q n p y)+A*exp (-q*n)) :=
        by positivity
      linarith only [hp]

theorem density25 [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V)
    (ha : 0 < A) (hd : D ≤ C)
    (hc : 4 * exp 3 * ratioCost δ (cap δ T) K (T+1)^2 * (A+1) ≤ C)
    (hs : Sliced P Q U δ K H A D q p)
    (hF : Valid F) (ht : AtAngle P Q U V H F y c) :
    angleDensity P Q U V H F y ≤ c * envelope (level P) (gap P Q) C q n p y := by
  by_cases hy : y ∈ band p
  · obtain ⟨R,hR,hr,he⟩ := hs y hy
    let z := ratioCost δ (cap δ T) K (T+1)
    have hz : 0 ≤ z := (exp_pos _).le
    have hm (w v : E p) (hw : scaled w v = y) :
        massAt P Q U V H F w v ≤ (c * ENNReal.ofReal z ^ 2) * R ∧
        (2*√p < ‖v‖ → massAt P Q U V H F w v = 0) := by
      by_cases hu : Three.Radial H w ∧ Three.Radial H v
      · exact ⟨mass_bound s h hU hV hF ht hw (hr w v hu.1 hu.2 hw) hR,
          fun hh => False.elim ((hu.2.size s.radial.cols).not_gt hh)⟩
      · simp [massAt_zero P Q U V F hu]
    refine (density_bound s.radial.three hy hm).trans ?_
    have hb := transfer (q := q) (n := n) (p := p) (y := y) (r := gap P Q) (x := level P)
      ha (sq_nonneg z) hd hc
    rw [ENNReal.ofReal_pow hz] at hb
    refine le_trans ?_ (mul_le_mul_right ((mul_le_mul_right he _).trans hb) c)
    exact le_of_eq (by ac_rfl)
  · simp [angleDensity,density,hy]


theorem pair_bounds [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V)
    (ha : 0 < A) (hd : D ≤ C)
    (hc : 4 * exp 3 * ratioCost δ (cap δ T) K (T+1)^2 * (A+1) ≤ C)
    (hs : Sliced P Q U δ K H A D q p) :
    PairBounds P Q U V H C q p := by
  refine ⟨fun _ hF => mangleDensity P Q hU.measurable hV.measurable H hF,
    fun _ hF => angle_density P Q hU.measurable hV.measurable H hF (by have := s.radial.three; omega),
    fun _ _ => density_support _,?_,fun _ hF _ _ ht => density25 s h hU hV ha hd hc hs hF ht⟩
  intro y
  simpa only [one_mul] using density25 s h hU hV ha hd hc hs unit_valid (unit_angle P Q U V H y)

end GraphClustering.Likelihood.Paper
end
