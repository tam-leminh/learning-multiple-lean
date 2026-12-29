module

public import ReplicateTests

/-! The restriction for one law. Both the tests and the cycle barriers act on residuals. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {G X : Type} [MeasurableSpace X]
variable {Ω : Type} [MeasurableSpace Ω]
variable {P Q : Model G X n p} {g : Fin m → G}
variable {f k : Cut G X m n p}
variable {b B R : ℝ} {t : Design b B} {A A' : G → Op n}
variable {j J : ℕ} {κ : ℕ → ℝ} {x z : Fin m → X}

def Pass (t : Design b B) (R : ℝ) (P : Model G X n p) (A : G → Op n)
    (J : ℕ) (κ : ℕ → ℝ) (g : Fin m → G) (x : Fin m → X) (Z : ArrayData m n p) :=
  Clear t R (A ∘ g) (P.w ∘ x) Z ∧
    ∀ j ∈ Icc 1 J, score (A ∘ g) j Z ≤ κ j

def restrict (t : Design b B) (R : ℝ) (P : Model G X n p) (A : G → Op n)
    (J : ℕ) (κ : ℕ → ℝ) : Cut G X m n p :=
  fun g => {u | Pass t R P A J κ g u.1 u.2}.indicator 1

theorem pass_meas (t : Design b B) (R : ℝ) (P : Model G X n p) (A : G → Op n)
    (J : ℕ) (κ : ℕ → ℝ) (g : Fin m → G) :
    MeasurableSet {u : (Fin m → X) × ArrayData m n p | Pass t R P A J κ g u.1 u.2} := by
  have hw : Measurable (fun u : (Fin m → X) × ArrayData m n p => P.w ∘ u.1) :=
    Measurable.of_eval fun i => P.mw.comp ((measurable_pi_apply i).comp measurable_fst)
  simp only [Pass,Set.ofPred_and]
  refine (clear_meas hw measurable_snd t R (A ∘ g)).inter ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le ((mscore (A ∘ g) j).comp measurable_snd) measurable_const

theorem good_restrict (t : Design b B) (R : ℝ) (P : Model G X n p) (A : G → Op n)
    (J : ℕ) (κ : ℕ → ℝ) : Good (restrict t R P A J κ (m := m)) :=
  fun g => measurable_one.indicator (pass_meas t R P A J κ g)

def Bounded (k : Cut G X m n p) := ∀ g u, k g u ≤ 1

theorem bounded_restrict (t : Design b B) (R : ℝ) (P : Model G X n p) (A : G → Op n)
    (J : ℕ) (κ : ℕ → ℝ) : Bounded (restrict t R P A J κ (m := m)) := by
  intro g u
  simp only [restrict,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply]
  split <;> simp

theorem both_one (P Q : Model G X n p) (hf : Bounded f) (hk : Bounded k)
    (g : Fin m → G) (x z : Fin m → X) : both P Q f k g x z ≤ 1 := by
  refine (lintegral_mono (μ := standard m n p) (g := fun _ => (1:ℝ≥0∞)) ?_).trans (by simp)
  exact fun Z => (mul_le_mul' (hf g (x,Z + means Q z)) (hk g (z,Z + means P x))).trans
    (by simp)

theorem both_le (hk : Bounded k) (s : Set (ArrayData m n p)) (hs : MeasurableSet s)
    (h : ∀ Z, Pass t R P A J κ g x (Z + means Q z) → Z ∈ s) :
    both P Q (restrict t R P A J κ) k g x z ≤ standard m n p s := by
  rw [← lintegral_indicator_one hs]
  apply lintegral_mono
  intro Z
  by_cases hu : Pass t R P A J κ g x (Z + means Q z)
  · have hz := h Z hu
    simp only [restrict,ite_eq_left hz,Pi.one_apply,Set.indicator,Set.mem_ofPred_eq,
      ite_eq_left hu,one_mul]
    exact hk g _
  · simp [restrict,Set.indicator,hu]

theorem both_score (hk : Bounded k) (hj : j ∈ Icc 1 J) :
    both P Q (restrict t R P A J κ) k g x z ≤
      standard m n p {Z | score (A ∘ g) j (Z + means Q z) ≤ κ j} :=
  both_le hk _ (measurableSet_le ((mscore _ _).comp
    (measurable_id.add measurable_const)) measurable_const) (fun _ h => h.2 j hj)

theorem both_clear (hk : Bounded k) :
    both P Q (restrict t R P A J κ) k g x z ≤
      standard m n p {Z | Clear t R (A ∘ g) (P.w ∘ x) (Z + means Q z)} :=
  both_le hk _ (clear_meas measurable_const
    (measurable_id.add measurable_const) t R (A ∘ g)) (fun _ h => h.1)


end GraphClustering.Replicate
end
