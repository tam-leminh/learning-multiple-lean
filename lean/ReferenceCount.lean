module

public import ReferenceCode

/-! The exact mass of a simple graph under a uniform stub permutation. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}


def indicator (g : Graph n) (w : Word n m) : ℝ := if Shows w g then 1 else 0

def simpleAvg (m : ℕ) (d : Fin n → ℕ) (g : Graph n) :=
  (∑ e : Slot m ≃ Stub d, indicator g (project d ∘ e)) / (size d).factorial

theorem simpleAvg_nonneg (m : ℕ) (d : Fin n → ℕ) (g : Graph n) :
    0 ≤ simpleAvg m d g := by
  unfold simpleAvg indicator
  positivity

theorem simpleAvg_zero (h : ¬(Path.Upper g ∧ degree g = d)) :
    simpleAvg m d g = 0 := by
  have hn (e : Slot m ≃ Stub d) : ¬ Shows (project d ∘ e) g := by
    intro he
    exact h ⟨he.1,(shows_hist he).symm.trans ((hist_comp _ e).trans (hist_project d))⟩
  simp [simpleAvg,indicator,hn]

theorem simpleAvg_count (hg : Path.Upper g) (hm : count g = m) :
    simpleAvg m (degree g) g =
      (m.factorial * (2:ℝ)^m * ways (degree g)) / (size (degree g)).factorial := by
  unfold simpleAvg
  congr 1
  refine Eq.trans ?_ ((shuffle (project (degree g)) (indicator (m := m) g)).trans ?_)
  · refine sum_congr ?_ fun _ _ => rfl
    ext; simp
  rw [hist_project]
  have he (w : Word n m) :
      (if hist w = degree g then indicator g w else 0) = indicator g w := by
    by_cases h : Shows w g
    · exact ite_eq_left (shows_hist h)
    · simp [indicator,h]
  simp_rw [he]
  refine Eq.trans (congrArg (· * (ways (degree g):ℝ)) (show _ =
    ∑ w : Word n m, indicator g w from sum_congr (by ext; simp) (fun _ _ => rfl))) ?_
  unfold indicator
  rw [sum_boole,← Fintype.card_subtype,word_count hg hm]
  push_cast
  rfl

theorem word_le {w : Word n m} (F : Graph n → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ g, Shows w g → F g = x) : ∑ g, indicator g w * F g ≤ x := by
  by_cases hs : ∃ g, Shows w g
  · obtain ⟨g,hg⟩ := hs
    rw [sum_eq_single g]
    · simp [indicator,hg,h g hg]
    · intro g' _ hne
      simp [indicator,show ¬ Shows w g' from fun hh => hne (shows_unique hh hg)]
    · simp
  · push Not at hs
    simpa [indicator,hs] using hx

theorem simpleAvg_le (F : Graph n → ℝ) (J : (Slot m ≃ Stub d) → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (he : ∀ (e : Slot m ≃ Stub d) g, Shows (project d ∘ e) g → F g = J e) :
    ∑ g, simpleAvg m d g * F g ≤ (∑ e, J e) / (size d).factorial := by
  simp only [simpleAvg,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  exact div_le_div_of_nonneg_right (sum_le_sum fun e _ => word_le F (hJ e) (he e))
    (by positivity)

theorem simpleAvg_sum (d : Fin n → ℕ) (hm : 2*m = size d) :
    ∑ g, simpleAvg m d g ≤ 1 := by
  have hc : Fintype.card (Slot m) = size d := by simpa [Slot] using (mul_comm m 2).trans hm
  let e : Slot m ≃ Stub d := Fintype.equivOfCardEq (hc.trans (stub_card d).symm)
  have hp : (0:ℝ) < (size d).factorial := by positivity
  have h := simpleAvg_le (fun _ : Graph n => 1) (fun _ : Slot m ≃ Stub d => 1)
    (fun _ => zero_le_one) (fun _ _ _ => rfl)
  simpa only [sum_const,card_univ,Fintype.card_equiv e,hc,nsmul_eq_mul,mul_one,
    div_self hp.ne'] using h

end GraphClustering.Reference
end
