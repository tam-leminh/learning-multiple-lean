module

public import ReferenceBound

/-! Interchanging a finite nonnegative sum and the conditional distributions of marks. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}
open GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Empirical
variable {P Q : Population ℓ} {x : Fin n → Label ℓ} {τ K L B : ℝ}
open MeasureTheory
variable {A S ρ M b : ℝ} {j : Fin n → Label ℓ} {z t : Fin n → ℝ}


theorem move_sum {I X : Type} [MeasurableSpace X] (μ : Measure X) (s : Finset I)
    (w : I → ℝ≥0∞) (F : I → X → ℝ≥0∞) :
    ∑ i ∈ s, w i * ∫⁻ x, F i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, w i * F i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (add_le_add (lintegral_const_mul_le _ _) ih).trans (le_lintegral_add _ _)

theorem move_post {I : Type} [Fintype I] (P : Population ℓ) (d : Fin n → ℕ)
    (w : I → ℝ≥0∞) (F : I → (Fin n → Label ℓ) → (Fin n → ℝ) → ℝ≥0∞) :
    ∑ i, w i * postMean P d (F i) ≤ postMean P d (fun x z => ∑ i, w i * F i x z) := by
  simp only [postMean,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  simp_rw [mul_left_comm (w _) (ENNReal.ofReal (postWeight P.η d x)) _]
  rw [← mul_sum]
  exact mul_le_mul_right (move_sum _ univ w (fun i => F i x)) _

theorem post_bound [NeZero ℓ] (P : Population ℓ) (d : Fin n → ℕ)
    {F : (Fin n → Label ℓ) → (Fin n → ℝ) → ℝ≥0∞} {D : ℝ≥0∞}
    (hF : ∀ x z, F x z ≤ D) : postMean P d F ≤ D := by
  obtain ⟨δ₀,R₀,hδ,hη,_⟩ := P.common_box P
  have he : ∑ x, ENNReal.ofReal (postWeight P.η d x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => post_nonneg hδ hη d x),
      post_sum hδ hη,ENNReal.ofReal_one]
  refine le_trans (b := ∑ x, ENNReal.ofReal (postWeight P.η d x)*D) ?_ ?_
  · refine sum_le_sum fun x _ => mul_le_mul_right ((lintegral_mono (hF x)).trans ?_) _
    simp
  · rw [← sum_mul,he,one_mul]

abbrev Aux (n ℓ : ℕ) := Fin n → Fin ℓ

theorem auxiliary_sum [NeZero ℓ] (P : Population ℓ) (g : Graph n) :
    ∑ a, ENNReal.ofReal (auxiliary P.η g a) = 1 := by
  obtain ⟨δ₀,R₀,hδ,hη,_⟩ := P.common_box P
  have hn (a : Aux n ℓ) : 0 ≤ auxiliary P.η g a :=
    prod_nonneg fun i _ => (posterior_pos hδ hη _ _).le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hn a)]
  change ENNReal.ofReal (∑ a : Aux n ℓ, ∏ i, posterior P.η (degree g i) (a i)) = 1
  rw [← Fintype.prod_sum (κ := fun _ => Fin ℓ) (fun i => posterior P.η (degree g i))]
  simp [posterior_sum hδ hη]

abbrev LocalTest (n ℓ : ℕ) := (Fin n → Label ℓ) → (Fin n → ℝ) → ℝ≥0∞
abbrev DoubleTest (n ℓ : ℕ) := (Fin n → Label ℓ) → (Fin n → ℝ) → LocalTest n ℓ
abbrev GraphTest (n ℓ : ℕ) := Graph n → Aux n ℓ → DoubleTest n ℓ

def doubleMean (P Q : Population ℓ) (d : Fin n → ℕ) (F : DoubleTest n ℓ) :=
  postMean P d fun x z => postMean Q d (F x z)

theorem double_move {I : Type} [Fintype I] (P Q : Population ℓ) (d : Fin n → ℕ)
    (w : I → ℝ≥0∞) (F : I → DoubleTest n ℓ) :
    ∑ i, w i * doubleMean P Q d (F i) ≤
      doubleMean P Q d (fun x z j t => ∑ i, w i * F i x z j t) := by
  unfold doubleMean
  refine (move_post P d w (fun i x z => postMean Q d (F i x z))).trans ?_
  exact sum_le_sum fun x _ => mul_le_mul_right
    (lintegral_mono fun z => move_post Q d w (fun i => F i x z)) _

def jointMean (P Q : Population ℓ) (F : GraphTest n ℓ) :=
  graphMean P.η fun g => ∑ a, ENNReal.ofReal (auxiliary P.η g a) *
    doubleMean P Q (degree g) (F g a)

def weighted (P : Population ℓ) (d : Fin n → ℕ) (F : GraphTest n ℓ) : DoubleTest n ℓ :=
  fun x z j t => simpleMean d fun g =>
    ∑ a, ENNReal.ofReal (auxiliary P.η g a) * F g a x z j t

theorem jointMean_le [NeZero ℓ] (P Q : Population ℓ) (F : GraphTest n ℓ) {D : ℝ≥0∞}
    (hF : ∀ d : Fin n → ℕ, Even (size d) → ∀ x z,
      postMean Q d (weighted P d F x z) ≤ D) : jointMean P Q F ≤ D := by
  obtain ⟨δ₀,R₀,hδ,hη,_⟩ := P.common_box P
  apply graphMean_le hδ hη (fun d g => ∑ a, ENNReal.ofReal (auxiliary P.η g a) *
    doubleMean P Q d (F g a))
  intro d hd
  let w (i : Graph n × Aux n ℓ) :=
    ENNReal.ofReal (simpleAvg (pairs d) d i.1) * ENNReal.ofReal (auxiliary P.η i.1 i.2)
  have hu := double_move P Q d w (fun i => F i.1 i.2)
  simp only [Fintype.sum_prod_type,w,mul_assoc,← mul_sum] at hu
  exact hu.trans (post_bound P d (hF d hd))

end GraphClustering.Reference
end
