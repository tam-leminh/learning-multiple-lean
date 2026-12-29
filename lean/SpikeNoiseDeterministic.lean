module

public import ProbeDiagonal

/-! The diagonal relation between C and J supplies a sharp deterministic upper bound for the comparison process. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.Spike

open GraphClustering.Probe InnerProductSpace ContinuousLinearMap

variable {n p : ℕ} {ι : Type} [Fintype ι] {s L ε t : ℝ}

theorem mixed_cs (b : OrthonormalBasis (Fin n) ℝ (E n)) {C J : Op n}
    {c : Fin n → ℝ} (hs : 0 < s) (hc : ∀ i, 0 ≤ c i) (hC : Diagonal C b c)
    (hJ : Diagonal J b (fun i => √(c i/(1+s*c i)))) {x : E n} (hx : ‖x‖ = 1) (y : E n) :
    0 ≤ 1 - s*‖J x‖^2 ∧ 0 ≤ ⟪y,C y⟫ ∧
      ⟪J x,y⟫^2 ≤ (1 - s*‖J x‖^2) * ⟪y,C y⟫ := by
  let u := fun i => ⟪b i,x⟫/√(1+s*c i)
  let v := fun i => √(c i) * ⟪b i,y⟫
  have hu : 1 - s*‖J x‖^2 = ∑ i, u i ^ 2 := by
    rw [sub_eq_iff_eq_add, hJ.norm_sq, mul_sum, ← sum_add_distrib]
    calc
      _ = ‖x‖^2 := by rw [hx,one_pow]
      _ = _ := by
        rw [← basis_energy b x]
        apply sum_congr rfl
        intro i _
        have hi := hc i
        rw [sq_sqrt (by positivity),show u i = _ from rfl, div_pow, sq_sqrt (by positivity)]
        field_simp
  have hv : ⟪y,C y⟫ = ∑ i, v i ^ 2 := by
    rw [hC.form]
    exact sum_congr rfl fun i _ => by rw [show v i = _ from rfl,mul_pow,sq_sqrt (hc i)]
  have he : ⟪J x,y⟫ = ∑ i, u i * v i := by
    conv_lhs => rw [← b.sum_repr x,hJ.sum,sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,b.repr_apply_apply,sqrt_div (hc i)]
    unfold u v
    ring
  rw [hu,hv,he]
  exact ⟨sum_nonneg (fun _ _ => sq_nonneg _),sum_nonneg (fun _ _ => sq_nonneg _),
    sum_mul_sq_le_sq_mul_sq _ _ _⟩

theorem gaussian_budget (b : OrthonormalBasis (Fin n) ℝ (E n)) {C J : Op n}
    {c : Fin n → ℝ} (hs : 0 < s) (hc : ∀ i, 0 ≤ c i) (hC : Diagonal C b c)
    (hJ : Diagonal J b (fun i => √(c i/(1+s*c i)))) {x : E n} {y : E p}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (g : E p) (z : E n) :
    ⟪‖J x‖ • y,g⟫ + ⟪J x,z⟫ ≤ √(‖g‖^2/s + ⟪z,C z⟫) := by
  obtain ⟨ha,hb,ht⟩ := mixed_cs b hs hc hC hJ hx z
  have hg : ⟪‖J x‖ • y,g⟫ ≤ ‖J x‖ * ‖g‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_norm,hy,mul_one] using
      real_inner_le_norm (‖J x‖ • y) g
  have hq : ⟪J x,z⟫ ≤ √(1-s*‖J x‖^2) * √⟪z,C z⟫ := by
    rw [← Real.sqrt_mul ha]
    exact le_sqrt_of_sq_le ht
  refine (add_le_add hg hq).trans (le_sqrt_of_sq_le ?_)
  have hp := sq_nonneg (√s*‖J x‖ * √⟪z,C z⟫ - √(1-s*‖J x‖^2)*(‖g‖/√s))
  rw [sub_sq,mul_pow,mul_pow,mul_pow,div_pow,sq_sqrt hs.le,sq_sqrt hb,sq_sqrt ha] at hp
  have hs' := Real.sqrt_pos.mpr hs
  rw [add_sq,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb]
  field_simp at hp ⊢
  nlinarith

end GraphClustering.Spike
end
