module

public import PairWord

/-! Smoothing a colour histogram when each pair contains an independent component. -/

@[expose] public section
noncomputable section
open Finset Fintype Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {C I J : Type} [Fintype C] [Fintype I] [Fintype J]
variable {x d : ℝ} {k m l : ℕ} {N : State C}


theorem mix_cubic (hx : 1 ≤ x) (hd : 0 < d) :
    d/(x+2)^3 + (1-d)/x^3 ≤ 1/(x+d/6)^3 := by
  have hh : 0 < x := by linarith
  have h₁ : (x/(x+2))^3 ≤ x/(x+2) :=
    pow_le_of_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      (by decide)
  have h₂ : (1:ℝ)-3*(d/6)/(x+d/6) ≤ (x/(x+d/6))^3 := by
    let v := x/(x+d/6)
    have hv : 0 < v := by unfold v; positivity
    have h : (1:ℝ)-3*(d/6)/(x+d/6) = 3*v-2 := by unfold v; field_simp; ring
    rw [h]
    nlinarith only [mul_nonneg (sq_nonneg (v-1)) (show 0 ≤ v+2 by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < x^3 by positivity)
  calc
    _ = d * (x/(x+2))^3 + (1-d) := by field_simp
    _ ≤ d * (x/(x+2)) + (1-d) := by gcongr
    _ ≤ 1-3*(d/6)/(x+d/6) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hx hd.le]
    _ ≤ _ := by rw [div_pow] at h₂; simpa [div_eq_mul_inv] using h₂

structure Pairs (a : C → ℝ) (P : C × C → ℝ) (d : ℝ) : Prop where
  prob : ∑ j, P j = 1
  lower : ∀ j, d*iid a j ≤ P j
  pos : 0 < d
  small : d ≤ 1

theorem step_hit (hc : Fintype.card C = 4) (hl : 0 < l) (hN : ∑ i, N i = l)
    (hk : k ≤ l) (x : State C) :
    (step (emp l N))^[k] (hit N) x ≤ cubic l * atom (emp l N) l N / (k+1:ℝ)^3 := by
  by_cases h : ∃ f : Fin k → C, x + hist f = N
  · obtain ⟨f,hf⟩ := h
    refine (step_atom_le (emp_nonneg _ _) N x k (hist f) hf).trans ?_
    rw [le_div_iff₀' (by positivity)]
    exact short_bound hc hl hN hk (by rw [hist_sum,Fintype.card_fin])
  · push Not at h
    have hh := atom_nonneg (emp_nonneg l N) l N
    have hh' := cubic_pos l
    rw [step_sum]
    simp only [hit,ite_eq_right (h _),mul_zero,sum_const_zero]
    positivity

theorem push_le {a : C → ℝ} {P : C × C → ℝ} (h : Pairs a P d)
    (ha : ∑ c, a c = 1) (F : State C → ℝ) (x : State C) {A B : ℝ}
    (h₁ : step a (step a F) x ≤ A) (h₂ : ∀ u, F u ≤ B) :
    link P F x ≤ d*A + (1-d)*B := by
  have hi : ∑ j, iid a j = 1 := by
    simp only [Fintype.sum_prod_type,iid,← mul_sum,ha,mul_one]
  have hh : ∑ j, (P j - d*iid a j) = 1-d := by rw [sum_sub_distrib,h.prob,← mul_sum,hi,mul_one]
  refine le_trans (b := d*link (iid a) F x + (∑ j, (P j - d*iid a j))*B) ?_ ?_
  · rw [link,link,push,push,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (h₂ (x+both j)) (sub_nonneg.mpr (h.lower j))]
  · rw [hh,iid_step]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ h.pos.le) le_rfl

def width (k m : ℕ) (d : ℝ) := (k:ℝ)+1 + d/6*m

theorem mixed_hit (hc : Fintype.card C = 4) (hl : 0 < l) (hN : ∑ i, N i = l)
    {P : C × C → ℝ} (h : Pairs (emp l N) P d) (hk : k+2*m ≤ l) (x : State C) :
    (link P)^[m] ((step (emp l N))^[k] (hit N)) x ≤
      cubic l * atom (emp l N) l N / (width k m d)^3 := by
  induction m generalizing k x with
  | zero => simpa [width] using step_hit hc hl hN (show k ≤ l by omega) x
  | succ m ih =>
    let a := emp l N
    let F := (step a)^[k] (hit N)
    let G := (link P)^[m] F
    let D := cubic l * atom a l N
    let X := width k m d
    have hd := h.pos
    have hx : 1 ≤ X := by
      unfold X width
      linarith [show 0 ≤ d/6*m by positivity,show 0 ≤ (k:ℝ) by positivity]
    have h₂ (v) : G v ≤ D / X^3 := ih (by omega : k+2*m ≤ l) v
    have h₁ : step a (step a G) x ≤ D/(X+2)^3 := by
      have he : step a (step a G) = (link P)^[m] ((step a)^[k+2] (hit N)) := by
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        exact ((push_commute a bump P both).iterate_right m).iterate_left 2 F
      rw [he,show X+2 = width (k+2) m d by unfold X width; push_cast; ring]
      exact ih (by omega) x
    rw [Function.iterate_succ_apply']
    refine (push_le h (emp_sum hl hN) G x h₁ h₂).trans ?_
    have hD : 0 ≤ D := mul_nonneg (cubic_pos _).le (atom_nonneg (emp_nonneg _ _) _ _)
    convert mul_le_mul_of_nonneg_left (mix_cubic hx hd) hD using 1
    · ring
    · rw [show width k (m+1) d = X+d/6 by unfold X width; push_cast; ring]
      ring

theorem pair_bound (hc : Fintype.card C = 4) (hl : 0 < l) (hN : ∑ i, N i = l)
    {P : C × C → ℝ} (h : Pairs (emp l N) P d) (hm : 2*m = l) :
    (∑ f : Slot m → C, if hist f = N then pairMass P f else 0) ≤
      (12/d)^3 * atom (emp l N) l N := by
  have ht := mixed_hit hc hl hN h (show 0+2*m ≤ l by omega) 0
  rw [Function.iterate_zero_apply,link_sum] at ht
  simp only [hit,zero_add,mul_ite,mul_one,mul_zero] at ht
  refine ht.trans ?_
  have hd := h.pos
  have hw : 0 < width 0 m d := by unfold width; positivity
  have hu : l+3 ≤ (12/d)*width 0 m d := by
    rw [← hm,width]
    push_cast
    field_simp
    linarith [h.small]
  rw [div_le_iff₀ (by positivity),mul_right_comm ((12/d)^3),← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (atom_nonneg (emp_nonneg _ _) _ _)
  refine le_trans (b := (l+3:ℝ)^3) ?_ (by gcongr)
  rw [cubic,pow_succ,sq]
  gcongr <;> norm_num

end GraphClustering.PairCount
end
