module

public import RowStatsEdge

/-! Finite graph averages for a vertex marked by its latent type. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath GraphClustering.Empirical
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable [NeZero ℓ] {i : Fin n} {h : Regime P n R}


def avg (P : Population ℓ) (f : Fin ℓ → ℝ) := ∑ u, P.π u * f u

omit [NeZero ℓ] in
theorem simple_avg (P : Population ℓ) (f : Fin ℓ → ℝ) :
    (∑ y, labelWeight P.η y * f y.1) = avg P f := by
  rw [Fintype.sum_prod_type,avg]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [labelWeight,Population.η]
  ring

theorem finite_sum (P : Population ℓ) (F : Vertex n ℓ → ℝ) (h : Regime P n R)
    (G : (Fin n → Label ℓ) → Graph n → ℝ) (hm : Measurable F)
    (hi : Integrable F (law P n))
    (hc : ∀ x g a, (∫ t, F ((x,g,a), t) ∂loadingLaw P.b x) = G x g) :
    (∫ v, F v ∂law P n) = jointAvg P.η P.τ G := by
  rw [h.integrate (G := fun y => G y.1 y.2) hm hi hc, Fintype.sum_prod_type, jointAvg]
  simp only [Path.weight,edgeAvg,mul_sum,mul_assoc]

omit [NeZero ℓ] in
theorem mark_avg (h : Regime P n R) (i : Fin n) (f : Fin ℓ → ℝ) :
    jointAvg P.η P.τ (fun x _ => f (x i).1) = avg P f := by
  have he (x : Fin n → Label ℓ) :
      edgeAvg (edgeRate P.η P.τ x) (fun _ => f (x i).1) = f (x i).1 := by
    rw [edgeAvg,← sum_mul,product_total (w := fun e => coin (edgeRate P.η P.τ x e))
      (fun _ => coin_total _),one_mul]
  rw [jointAvg]
  simp_rw [he]
  rw [coord (W := fun _ : Fin n => labelWeight P.η) (fun _ => h.valid.mass)
    i (fun u => f u.1)]
  exact simple_avg P f

omit [NeZero ℓ] in
theorem marked_edge (h : Regime P n R) (i j : Fin n) (hij : i ≠ j) (f : Fin ℓ → ℝ) :
    (∑ x : Fin n → Label ℓ, (∏ t, labelWeight P.η (x t)) *
      (Empirical.link P.η P.τ n (x i) (x j) * f (x i).1)) =
      avg P (fun u => P.a u * f u) * (P.D/n) := by
  rw [pair_coord (W := fun _ : Fin n => labelWeight P.η) (fun _ => h.valid.mass) hij
    (fun u v => Empirical.link P.η P.τ n u v * f u.1)]
  rw [← simple_avg,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [← mul_assoc,← sum_mul,h.valid.average]
  rw [Population.η]
  ring

omit [NeZero ℓ] in
theorem marked_degree (h : Regime P n R) (i : Fin n) (f : Fin ℓ → ℝ) :
    jointAvg P.η P.τ (fun x G => (degree G i : ℝ) * f (x i).1) =
      (n-1:ℝ)/n * (P.D * avg P (fun u => P.a u * f u)) := by
  have he (x : Fin n → Label ℓ) :
      edgeAvg (edgeRate P.η P.τ x) (fun G => (degree G i : ℝ) * f (x i).1) =
      ∑ j ∈ univ.erase i, Empirical.link P.η P.τ n (x i) (x j) * f (x i).1 := by
    rw [← sum_mul,← degree_eq]
    unfold edgeAvg
    rw [sum_mul]
    simp only [mul_assoc]
  rw [jointAvg]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  trans ∑ _ ∈ univ.erase i, avg P (fun u => P.a u * f u) * (P.D/n)
  · exact sum_congr rfl fun j hj => marked_edge h i j (Ne.symm (mem_erase.mp hj).1) f
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub h.pos,Nat.cast_one]
  ring

omit [NeZero ℓ] in
theorem degree_square (h : Regime P n R) (i : Fin n) :
    jointAvg P.η P.τ (fun _ G => (degree G i : ℝ)^2) ≤ R^2 + R := by
  have hn := h.pos
  have h0 : 0 ≤ R := zero_le_one.trans h.valid.big
  have hh (x : Fin n → Label ℓ) :
      (∑ e, probAt i (edgeRate P.η P.τ x) e) ∈ Set.Icc (0:ℝ) R := by
    rw [← expected,degree_eq]
    refine ⟨sum_nonneg fun j _ => (h.valid.prob n _ _).1,?_⟩
    refine (sum_le_sum fun j _ => (h.valid.prob n (x i) (x j)).2).trans ?_
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin,Nat.cast_sub hn,Nat.cast_one]
    field_simp
    linarith
  rw [jointAvg]
  calc
    _ ≤ ∑ x : Fin n → Label ℓ, (∏ t, labelWeight P.η (x t)) * (R^2+R) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
        (prod_nonneg fun _ _ => h.valid.nonneg _)
      exact (squared _ _).trans (add_le_add
        (pow_le_pow_left₀ (hh x).1 (hh x).2 _) (hh x).2)
    _ = _ := by
      rw [← sum_mul,product_total (w := fun _ : Fin n => labelWeight P.η)
        (fun _ => h.valid.mass),one_mul]

end GraphClustering.RowStats
end
