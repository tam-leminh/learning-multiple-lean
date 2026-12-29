module

public import ReplicateJoint

/-! Initial restrictions on the iid experiment and their observation densities. -/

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
variable [MeasurableSpace G] [Fintype G] [MeasurableSingletonClass G]
variable {q : Measure G}
variable {ρ : Measure (G × X)} {D : Set (G × X)}
variable {ε : ℝ}

structure Initial (q : Measure G) (P : Model G X n p) (ρ : Measure (G × X))
    (D : Set (G × X)) (ε : ℝ) : Prop where
  prob : IsProbabilityMeasure ρ
  measurable : MeasurableSet D
  mass : ENNReal.ofReal (1-ε) ≤ ρ D
  support : ∀ o x, P.a o x ≠ 0 → (o,x) ∈ D
  calibration : ∀ F : G × X → ℝ≥0∞, Measurable F →
    (∫⁻ o, ∫⁻ x, P.a o x * F (o,x) ∂P.μ o ∂q) = ∫⁻ r in D, F r ∂ρ

def initialSet (D : Set (G × X)) (m : ℕ) : Set (Fin m → G × X) :=
  Set.univ.pi (fun _ => D)

omit [Fintype G] [MeasurableSingletonClass G] in
theorem Initial.mass_iid (h : Initial q P ρ D ε) (he : ε ≤ 1) (m : ℕ) :
    ENNReal.ofReal (1-m*ε) ≤ iid m ρ (initialSet D m) := by
  have := h.prob
  rw [iid,initialSet,Measure.pi_pi,prod_const,card_univ,Fintype.card_fin]
  have hb := one_add_mul_le_pow (a := -ε) (by linarith) m
  rw [mul_neg,← sub_eq_add_neg,← sub_eq_add_neg] at hb
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  rw [ENNReal.ofReal_pow (by linarith)]
  exact pow_le_pow_left h.mass m

omit [Fintype G] [MeasurableSingletonClass G] in
theorem Initial.image (h : Initial q P ρ D ε) :
    Image q P.μ (fun _ => Measure.dirac ()) (fun o x => P.a o x.1)
      (fun o x => (o,x.1)) (ρ.restrict D) := by
  intro s hs
  rw [← lintegral_indicator_one hs,← h.calibration _ (measurable_one.indicator hs)]
  simp only [lintegral_dirac]

theorem Initial.calibrate_iid [IsProbabilityMeasure q] (h : Initial q P ρ D ε)
    {F : (Fin m → G × X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ g, ∫⁻ x, weight P g x * F (fun i => (g i,x i)) ∂draws P.μ g ∂iid m q) =
      ∫⁻ r in initialSet D m, F r ∂iid m ρ := by
  have := h.prob
  rw [iid, iid,initialSet,Measure.restrict_pi_pi]
  have ht := tensor (fun o => (P.ma o).comp (measurable_fst (β := Unit)))
    (fun o => (measurable_const (a := o)).prodMk measurable_fst) h.image hF
  simp only [Function.comp_apply,lintegral_const,measure_univ,mul_one] at ht
  exact ht

def ctx (r : Fin m → G × X) := fun i => (r i).1
def lat (r : Fin m → G × X) := fun i => (r i).2

def latentTest (P : Model G X n p) (f : Cut G X m n p) (F : View G m n p → ℝ≥0∞)
    (r : Fin m → G × X) :=
  ∫⁻ Z, f (ctx r) (lat r,Z) * F (ctx r,Z + means P (lat r)) ∂standard m n p

theorem mlatentTest (P : Model G X n p) (hf : Good f)
    {F : View G m n p → ℝ≥0∞} (hF : Measurable F) : Measurable (latentTest P f F) := by
  have hm : Measurable (Function.uncurry f) := measurable_from_prod_countable_right hf
  have hc : Measurable (ctx (m := m) (G := G) (X := X)) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hx : Measurable (lat (m := m) (G := G) (X := X)) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).snd
  exact Measurable.lintegral_prod_right'
    ((hm.comp ((hc.comp measurable_fst).prodMk
      ((hx.comp measurable_fst).prodMk measurable_snd))).mul
      (hF.comp ((hc.comp measurable_fst).prodMk
        (measurable_snd.add ((mmeans P).comp (hx.comp measurable_fst))))))

theorem Initial.observation [IsProbabilityMeasure q] (h : Initial q P ρ D ε)
    (hf : Good f) {F : View G m n p → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, density P f r * F r ∂reference q m n p) =
      ∫⁻ r in initialSet D m, latentTest P f F r ∂iid m ρ := by
  rw [marginal q P hf hF,← h.calibrate_iid (mlatentTest P hf hF)]
  apply lintegral_congr
  intro g
  apply lintegral_congr
  intro x
  have hc : ctx (fun i => (g i,x i)) = g := rfl
  have hx : lat (fun i => (g i,x i)) = x := rfl
  simp only [latentTest,hc,hx]


end GraphClustering.Replicate
end
