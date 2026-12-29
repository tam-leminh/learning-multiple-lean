module

public import PressureOriginalMax

/-! The size-biased Jensen bound for the pressure derivative in Step 5. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {w c : ℕ → ℝ} {D ρ a h g J β y x s t : ℝ}

/-- The increasing, concave function G_t. -/
def G (t s : ℝ) : ℝ := (t+s)/(1+t*s)

theorem G_bound (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 ≤ G t s ∧ G t s ≤ t+s := by
  unfold G
  exact ⟨by positivity,div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))⟩

theorem G_mono (ht : 0 ≤ t) (ht' : t < 1) :
    StrictMonoOn (G t) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold G
  field_simp
  have hv : 0 < 1-t^2 := by nlinarith
  linarith only [mul_pos (sub_pos.mpr hxy) hv]

/-- A supporting line for G_t, in the form used after size biasing. -/
theorem G_tangent (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    G t x ≤ G t y + ((1-t^2)/(1+t*y)^2)*(x-y) := by
  have hv : 0 ≤ 1-t^2 := by nlinarith
  have hu := mul_le_mul_of_nonneg_left (scalar_tangent ht hx hy) hv
  have he (z : ℝ) (hz : 0 ≤ z) : G t z = t+(1-t^2)*(z/(1+t*z)) := by
    unfold G
    field_simp
    ring
  rw [he x hx,he y hy]
  apply sub_le_iff_le_add'.mp
  convert hu using 1 <;> ring

theorem G_comp (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    G (G t x) y = G t (G x y) := by
  unfold G
  field_simp
  ring

/-- The h derivative divided by k at fixed β is controlled by the
previous order's hyperbolic tangent and its linear bound. -/
theorem G_step (hh : 0 ≤ h) (hb : 0 ≤ β) (k : ℕ) :
    G (tanh ((↑(k+1:ℕ):ℝ)*h)) β ≤ G (tanh h) (k*tanh h + β) := by
  have ht := tanh_nonneg hh
  have hs : 0 ≤ (k:ℝ)*h := by positivity
  rw [Nat.cast_succ,add_mul,one_mul,add_comm _ h,tanh_add hh hs]
  change G (G (tanh h) (tanh (k*h))) β ≤ _
  rw [G_comp ht (tanh_nonneg hs) hb]
  have hu := G_bound (tanh_nonneg hs) hb
  exact (G_mono ht (Real.tanh_lt_one _)).monotoneOn hu.1 (show 0 ≤ k*tanh h + β by positivity)
    (hu.2.trans (add_le_add (tanh_mul_le k hh) le_rfl))

theorem G_term (hh : 0 ≤ h) (hb : 0 ≤ β) (k : ℕ) (hy : 0 ≤ y) :
    k * G (tanh (k*h)) β ≤ (k:ℝ)*G (tanh h) y +
      ((1-(tanh h)^2)/(1+tanh h*y)^2)*((k:ℝ)*(k-1)*tanh h+k*β-k*y) := by
  cases k with
  | zero => simp
  | succ k =>
    have ht := tanh_nonneg hh
    have hu := (G_step hh hb k).trans (G_tangent ht (Real.tanh_lt_one _) (by positivity) hy)
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (k+1))).trans_eq ?_
    simp only [Nat.cast_succ]
    ring

/-- Mean of the h derivatives of the tilted log partition functions, with
the loading parameter held fixed. -/
def meanSlope (w c : ℕ → ℝ) (h β : ℝ) :=
  ∑' k, w k * (k * G (tanh (k*h)) (β*c k))

theorem Law.G_sum (H : Law w c a) (hh : 0 ≤ h) (hb : 0 ≤ β) :
    HasSum (fun k => w k * (k * G (tanh (k*h)) (β*c k))) (meanSlope w c h β) := by
  apply Summable.hasSum
  have hn (k : ℕ) := G_bound (tanh_nonneg (show 0 ≤ (k:ℝ)*h by positivity))
    (mul_nonneg hb (H.signal k))
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (H.nonneg k)
    (mul_nonneg (Nat.cast_nonneg k) (hn k).1)) ?_ (H.first.mul_right (1+β*2))
  intro k
  rw [mul_assoc (w k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hn k).2.trans
    (add_le_add (Real.tanh_lt_one _).le (mul_le_mul_of_nonneg_left (H.bounded k) hb)))
    (Nat.cast_nonneg k)) (H.nonneg k)

theorem Moments.nonneg (A : Moments w c D ρ a g J) (H : Law w c a) : 0 ≤ g := by
  have he := hasSum_le (fun k : ℕ => mul_le_mul_of_nonneg_left
    (show (k:ℝ) ≤ (k:ℝ)^2 by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k)
    (H.nonneg k)) A.first A.second
  by_contra! hg
  linarith only [he,mul_neg_of_pos_of_neg A.mean_pos hg]

/-- Jensen with weights w k * k / D, with the common factor D retained. -/
theorem Law.G_jensen (H : Law w c a) (A : Moments w c D ρ a g J)
    (hh : 0 ≤ h) (hb : 0 ≤ β) :
    meanSlope w c h β ≤ D * G (tanh h) (g*tanh h + J*β) := by
  let y := g*tanh h + J*β
  have hy : 0 ≤ y := add_nonneg (mul_nonneg (A.nonneg H) (tanh_nonneg hh))
    (mul_nonneg A.mixed.le hb)
  have hz := (((A.second.sub A.first).mul_right (tanh h)).add
    (A.endpoint.mul_right β)).sub (A.first.mul_right y)
  rw [show (D*(1+g)-D)*tanh h+D*J*β-D*y = 0 by unfold y; ring] at hz
  have hu := (A.first.mul_right (G (tanh h) y)).add
    (hz.mul_left ((1-(tanh h)^2)/(1+tanh h*y)^2))
  rw [mul_zero,add_zero] at hu
  refine hasSum_le ?_ (H.G_sum hh hb) hu
  intro k
  refine (mul_le_mul_of_nonneg_left (G_term hh (mul_nonneg hb (H.signal k)) k hy)
    (H.nonneg k)).trans_eq ?_
  ring

theorem Law.G_decrease (H : Law w c a) (A : Moments w c D ρ a g J) (hh : 0 < h) :
    G (tanh h) (g*tanh h + J*mu w c a h) < G (tanh h) (tanh h/ρ) := by
  have ht := tanh_nonneg hh.le
  refine G_mono ht (Real.tanh_lt_one _) (add_nonneg (mul_nonneg (A.nonneg H) ht)
    (mul_nonneg A.mixed.le (H.mu_nonneg hh.le))) (div_nonneg ht A.rho.le) ?_
  apply lt_of_mul_lt_mul_left _ A.mean_pos.le
  have he := A.stationary_bound H hh
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end GraphClustering.Pressure.Original
end
