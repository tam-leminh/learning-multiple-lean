module

public import CubeSmooth

/-! The family of populations at the boundary and the open conditions on its cells. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given}
variable (P : Population ℓ)

abbrev Coords (ℓ : ℕ) := (Fin ℓ → Fin 3 → ℝ) × ℝ × ℝ

def cells (e : Triple ℓ) := fun k => prob (e.1 k) (e.2.1 k)
def coords (x : Point i j g) : Coords ℓ :=
  (cells (triple P x), interaction P x, level P x)

def independent (P : Population ℓ) : Coords ℓ :=
  (fun _ _ => 1/3, P.τ, strength P (star P))

theorem coords_zero [NeZero ℓ] (ht : P.τ ≠ 0) (hb : P.B < 1) :
    coords P (0 : Point i j g) = independent P := by
  rw [coords, independent, triple_zero P ht hb, interaction_zero, level_zero]
  exact congrArg (fun f => (f,P.τ,strength P (star P))) (funext fun _ => funext prob_star)

theorem smooth_coords {x : Point i j g} (h : Regular P x) :
    ContDiffAt ℝ ∞ (coords P) x := by
  have ht := smooth_triple P h
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun k => ?_)
    ((smooth_interaction P).prodMk (smooth_level P))
  exact prob_smooth (contDiffAt_pi.mp ht.fst k) (contDiffAt_pi.mp ht.snd.fst k)

structure Valid (P : Population ℓ) (x : Point i j g) : Prop where
  regular : Regular P x
  positive : ∀ k a, 0 < cells (triple P x) k a
  mean : ∀ k, 2/3 ≤ (triple P x).1 k
  small : |interaction P x| < 1

def law (x : Point i j g) (h : Valid P x) : Population ℓ where
  «π» := P.π
  a := P.a
  D := P.D
  b := fun k => loading ((triple P x).1 k) ((triple P x).2.1 k)
  τ := interaction P x
  ν := level P x
  positive := P.positive
  total := P.total
  propensity := P.propensity
  ordered := P.ordered
  prob := fun k => loading_prob (h.positive k)
  support := fun k => loading_support _ _
  mean_a := P.mean_a
  mean_b := by
    refine Eq.trans ?_ (expect_q P x)
    exact sum_congr rfl fun k _ => congrArg (P.π k * ·) (loading_mean (h.positive k))
  degree_pos := P.degree_pos
  interaction := h.small
  strength := h.regular.level_pos

theorem law_triple (x : Point i j g) (h : Valid P x) :
    (law P x h).triple = triple P x := by
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) rfl)
  · exact loading_mean (h.positive k)
  · exact loading_root (h.positive k)

theorem law_boundary [NeZero ℓ] (x : Point i j g) (h : Valid P x) :
    (law P x h).AtBoundary := by
  let Q := law P x h
  refine ⟨Q.graph_level.symm.trans_lt h.regular.subcrit, ?_⟩
  rw [← Population.raw_product,law_triple]
  change level P x ^ 2 * rawProduct P.η (triple P x) (triple P x) = 1
  rw [← phi_eq]
  exact (Regular.eq P h.regular).2

theorem law_marginal {x : Point i j g} (h : Valid P x) (hr : g 2 = true) :
    (∑ k, ENNReal.ofReal (P.π k) • (law P x h).b k) = loading 1 rStar := by
  refine (marginal P _ _ h.positive).trans ?_
  simp only [triple,expect_q,expect_r,delta_known x hr,add_zero]

theorem valid_nhds [NeZero ℓ] (hij : i < j) (ht : P.τ ≠ 0) (hb : P.B < 1) :
    ∀ᶠ x : Point i j g in 𝓝 0, Valid P x := by
  have h := regular_zero (g := g) P hij ht hb
  have hcell : ∀ᶠ x : Point i j g in 𝓝 0, ∀ k a, 0 < cells (triple P x) k a := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro a
    have hc : ContinuousAt (fun x => cells (triple P x) k a) (0 : Point i j g) :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp (smooth_coords P h).fst k) a).continuousAt
    exact hc.eventually (lt_mem_nhds (by
      change 0 < prob ((triple P (0 : Point i j g)).1 k) ((triple P (0 : Point i j g)).2.1 k) a
      rw [triple_zero P ht hb]
      change 0 < prob 1 rStar a
      rw [prob_star]; norm_num))
  have hq : ∀ᶠ x : Point i j g in 𝓝 0, ∀ k, 2/3 < q P x k := by
    apply eventually_all.mpr
    intro k
    exact (contDiffAt_pi.mp (smooth_q (x := (0 : Point i j g)) P) k).continuousAt.eventually
      (lt_mem_nhds (by simp [q_zero]; norm_num))
  have hu : ∀ᶠ x : Point i j g in 𝓝 0, |interaction P x| < 1 :=
    (smooth_interaction (x := (0 : Point i j g)) P).continuousAt.abs.eventually
      (gt_mem_nhds (by simpa only [interaction_zero] using P.interaction))
  filter_upwards [regular_nhds P h,hcell,hq,hu] with x hh ha hq hx
  exact ⟨hh,ha,fun k => (hq k).le,hx⟩

end GraphClustering.Cube
end
