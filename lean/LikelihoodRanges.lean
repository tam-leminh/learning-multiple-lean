module

public import ReferenceLarge
public import ThreeMarginal

/-! Deriving the uniform rate and interaction ranges from the primitive population bounds. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {l u a₀ a₁ t₀ t₁ B₀ e : ℝ}


def margin (l a₀ t₀ t₁ B₀ e : ℝ) :=
  min 1 (min (l/2) (min (l*a₀) (min (t₀^2) (min (1-t₁) (min (1-B₀) e)))))

theorem margin_pos (hl : 0 < l) (ha : 0 < a₀) (ht : 0 < t₀) (ht' : t₁ < 1)
    (hb : B₀ < 1) (he : 0 < e) :
    0 < margin l a₀ t₀ t₁ B₀ e := by
  have hh := sub_pos.mpr ht'
  have hh' := sub_pos.mpr hb
  unfold margin
  positivity

theorem population_range (hl : 0 < l) (ha : 0 < a₀) (ht : 0 < t₀) (ht' : t₁ < 1)
    (hb : B₀ < 1) (he : 0 < e)
    (hd : l ≤ P.D) (hu : P.D ≤ u) (ha₀ : ∀ i, a₀ ≤ P.a i) (ha₁ : ∀ i, P.a i ≤ a₁)
    (hτ : t₀ ≤ |P.τ|) (hτ' : |P.τ| ≤ t₁) (hg : P.B ≤ B₀) (hs : level P ≤ 2) :
    Range P (margin l a₀ t₀ t₁ B₀ e) (max 1 (max u (u*a₁))) := by
  let r := margin l a₀ t₀ t₁ B₀ e
  have hh : r ≤ 1 ∧ r ≤ l/2 ∧ r ≤ l*a₀ ∧ r ≤ t₀^2 ∧ r ≤ 1-t₁ ∧ r ≤ 1-B₀ ∧ r ≤ e := by
    simp only [← le_min_iff]
    exact le_rfl
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hh
  refine ⟨margin_pos hl ha ht ht' hb he,h₁,le_max_left _ _,?_,
    hu.trans ((le_max_left _ _).trans (le_max_right _ _)),?_,?_,?_,?_,?_,hs⟩
  · change 2*r ≤ _
    linarith
  · exact fun i => h₃.trans (mul_le_mul hd (ha₀ i) ha.le P.degree_pos.le)
  · exact fun i => (mul_le_mul hu (ha₁ i) (P.propensity i).le
      (P.degree_pos.le.trans hu)).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact h₄.trans ((pow_le_pow_left₀ ht.le hτ 2).trans_eq (sq_abs _))
  · exact hτ'.trans (by change _ ≤ 1-r; linarith)
  · exact hg.trans (by change _ ≤ 1-r; linarith)

theorem population_box {r : ℝ} (ha : 0 < a₀) (hr : 0 < r)
    (hd : l ≤ P.D) (hu : P.D ≤ u) (ha₀ : ∀ i, a₀ ≤ P.a i) (ha₁ : ∀ i, P.a i ≤ a₁)
    (hw : ∀ i, r ≤ P.π i) (hg : ∀ i j, i < j → P.a i + r ≤ P.a j) :
    InBox (min r (min (l*a₀) (l*r))) (max 1 (max u (u*a₁))) P.η := by
  refine ⟨fun i => (min_le_left _ _).trans (hw i),fun i => ?_,P.total,
    fun i => ?_,fun i => ?_,fun i j h => ?_⟩
  · exact (single_le_sum (f := P.π) (fun k _ => (P.positive k).le) (mem_univ i)).trans_eq P.total
  · exact (min_le_of_right_le (min_le_left _ _)).trans
      (mul_le_mul hd (ha₀ i) ha.le P.degree_pos.le)
  · exact (mul_le_mul hu (ha₁ i) (P.propensity i).le (P.degree_pos.le.trans hu)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · have hh := mul_le_mul_of_nonneg_left (hg i j h) P.degree_pos.le
    rw [mul_add] at hh
    exact le_trans (add_le_add_right ((min_le_of_right_le (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_right hd hr.le)) _) hh

end GraphClustering.Likelihood
end
