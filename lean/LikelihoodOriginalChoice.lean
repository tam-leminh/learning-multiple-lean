module

public import Lemma25
public import PressureOriginalEmpSeries

/-! A single restriction for Lemma 25 that also enforces the original
empirical condition and the loading support at every retained vertex. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Likelihood

open Filter Real MeasureTheory LocalLaw PairTest Reference
open scoped ENNReal Classical

variable {n p ℓ : ℕ} {δ T b ε J : ℝ} {P : Population ℓ} {A : Set (Vertex n ℓ)}

def originalChosen [NeZero ℓ] (P : Population ℓ) (δ T ε J : ℝ) (A : Set (Vertex n ℓ)) :=
  chosen P δ T (tolerance δ T ε)
    (A ∩ {v | Pressure.Original.Emp P v (J / √n) ∧ ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2})

private theorem support_measurable (n ℓ : ℕ) :
    MeasurableSet {v : Vertex n ℓ | ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc

/-- The two additional conditions use only the allowance for the supplied
event A. The other tolerances and constants in the guarantee are unchanged. -/
theorem original_guarantee [NeZero ℓ] (he : 0 < ε) (he' : ε < 1)
    (s : Size δ T (tolerance δ T ε) b (radius ε) n p) (h : Range P δ T)
    (hma : MeasurableSet A) (ha : Empirical.law P n Aᶜ ≤ ENNReal.ofReal (ε/6))
    (hj : Empirical.law P n {v | ¬ Pressure.Original.Emp P v (J / √n)} ≤ ENNReal.ofReal (ε/6)) :
    let U := originalChosen P δ T ε J A
    Guarantee h A U ε (sizeCost δ T b ε) p ∧
      ∀ v ∈ U, Pressure.Original.Emp P v (J / √n) ∧ ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2 := by
  let E := {v : Vertex n ℓ | Pressure.Original.Emp P v (J / √n)}
  let B := {v : Vertex n ℓ | ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2}
  have hz : Empirical.law P n Bᶜ = 0 :=
    ae_iff.mp (vertexLaw_support (n := n) P.η P.τ P.support)
  have hm : MeasurableSet (A ∩ (E ∩ B)) :=
    hma.inter ((Pressure.Original.Emp_measurable P n _).inter (support_measurable n ℓ))
  have hl : Empirical.law P n (A ∩ (E ∩ B))ᶜ ≤ ENNReal.ofReal (ε/3) := by
    rw [Set.compl_inter, Set.compl_inter]
    have hEB : Empirical.law P n (Eᶜ ∪ Bᶜ) ≤ ENNReal.ofReal (ε/6) := by
      refine (measure_union_le _ _).trans ?_
      rw [hz, add_zero]
      exact hj
    refine (measure_union_le _ _).trans ((add_le_add ha hEB).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hg := guarantee he he' s h hm hl
  exact ⟨⟨hg.restricted,fun _ hv => (hg.subset hv).1,hg.event_meas,hg.prob,hg.retained,
    hg.norm,hg.mass,hg.obs⟩,fun _ hv => (hg.subset hv).2⟩

/-- The choice of J and the minimum size are uniform over the original
class of populations and all measurable events with the stated error. -/
theorem original_choice (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
      ∀ ℓ, ∀ [NeZero ℓ], ∀ P : Population ℓ, ∀ h : Range P δ T,
      ∀ A : Set (Vertex n ℓ), MeasurableSet A →
      Empirical.law P n Aᶜ ≤ ENNReal.ofReal (ε/6) →
      let U := originalChosen P δ T ε J A
      Guarantee h A U ε (sizeCost δ T b ε) p ∧
        ∀ v ∈ U, Pressure.Original.Emp P v (J / √n) ∧ ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2 := by
  obtain ⟨J,hJ,hbound⟩ := Pressure.Original.Emp_high_probability
    (le_max_left 1 (Reference.cap δ T)) (by positivity : 0 < ε/6)
  refine ⟨J,hJ,?_⟩
  filter_upwards [eventually_size hd ht hb (tolerance_pos δ T he) (radius_pos he he')]
    with n hn
  intro p hp ℓ _ P h A hm ha
  exact original_guarantee he he' (hn p hp) h hm ha
    (hbound ℓ n P (by rw [max_eq_right h.valid.big]; exact (hn p hp).rows.regime h))

end GraphClustering.Likelihood
end
