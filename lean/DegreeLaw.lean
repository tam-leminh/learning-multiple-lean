module

public import DegreeGraph
public import DegreeConcentration
public import Mathlib.Tactic.FieldSimp

/-! The HCSBM graph marginal after integrating out the vertex labels. -/

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Degree

variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {τ : ℝ}

theorem rate_bounds (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (x : Fin n → Label ℓ) (e : Edge n) :
    edgeRate η τ x e ∈ Set.Icc (0:ℝ) (2*R^2/δ/n) := by
  have hd : δ ≤ mean η := by
    calc
      δ = ∑ i, η.1 i * δ := by rw [← sum_mul, hη.total, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate i) (hδ.le.trans (hη.weight i))
  have hm := hδ.trans_le hd
  have hi := hδ.le.trans (hη.rate (x e.1).1)
  have hj := hδ.le.trans (hη.rate (x e.2).1)
  have hR := hi.trans (hη.rate_le _)
  have hmul : η.2 (x e.1).1 * η.2 (x e.2).1 ≤ R^2 := by
    rw [sq]
    exact mul_le_mul (hη.rate_le _) (hη.rate_le _) hj hR
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hb : (if (x e.1).2 = (x e.2).2 then 1+τ else 1-τ) ∈ Set.Icc (0:ℝ) 2 := by
    split <;> constructor <;> linarith
  unfold edgeRate
  split
  · refine ⟨div_nonneg (mul_nonneg (mul_nonneg hi hj) hb.1) (by positivity), ?_⟩
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_comm (2:ℝ)]
    exact (div_le_div_of_nonneg_right (mul_le_mul hmul hb.2 hb.1 (sq_nonneg _)) hm.le).trans
      (div_le_div_of_nonneg_left (by positivity) hδ hd)
  · exact ⟨le_rfl, by positivity⟩

theorem label_total (hη : InBox δ R η) : ∑ u, labelWeight η u = 1 := by
  unfold Label
  rw [Fintype.sum_prod_type]
  simpa only [Fintype.sum_bool, labelWeight, add_halves] using hη.total

theorem coin_total (p : ℝ) : ∑ b, coin p b = 1 := by
  simp [coin]

theorem graph_mono (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) {F G : Graph n → ℝ} (h : ∀ g, F g ≤ G g) :
    graphAvg η τ F ≤ graphAvg η τ G := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ =>
    div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num))
  apply sum_le_sum
  intro g _
  refine mul_le_mul_of_nonneg_left (h g) (prod_nonneg ?_)
  intro e _
  have hp := rate_bounds hδ hη ht x e
  unfold coin
  split
  · exact hp.1
  · exact sub_nonneg.mpr (hp.2.trans (div_le_one_of_le₀ hn (by positivity)))

theorem graph_sum (η : Param ℓ) (τ : ℝ) {ι : Type*} [Fintype ι] (F : ι → Graph n → ℝ) :
    graphAvg η τ (fun g => ∑ i, F i g) = ∑ i, graphAvg η τ (F i) := by
  unfold graphAvg edgeAvg
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  simp only [mul_sum]
  exact sum_comm

theorem graph_total (hη : InBox δ R η) (τ : ℝ) :
    graphAvg (n:=n) η τ (fun _ => 1) = 1 := by
  have he (p : Edge n → ℝ) : edgeAvg p (fun _ => 1) = 1 := by
    simp only [edgeAvg, mul_one]
    exact product_total (w := fun e => coin (p e)) (fun _ => coin_total _)
  simp only [graphAvg, he, mul_one]
  exact product_total (w := fun _ : Fin n => labelWeight η) (fun _ => label_total hη)

end GraphClustering.Degree
end
