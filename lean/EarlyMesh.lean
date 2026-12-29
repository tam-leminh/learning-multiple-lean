module

public import IntervalPartners
public import EarlyThreshold

/-! A deterministic net inside the prior cube with the full dimension exponent. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit GraphClustering.Cube GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology NNReal ENNReal ContDiff RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z x y : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c ξ b η α L : ℝ}
variable {h : Region P a u U z r K} {m n p k : ℕ} {levels : ℕ → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]


def point (z : I → ℝ) (r : ℝ) (k : ℕ) (v : I → Fin (2^k+1)) : I → ℝ :=
  fun a => z a - r + 2*r*(v a).val / (2:ℝ)^k

def mesh (z : I → ℝ) (r : ℝ) (k : ℕ) : Finset (I → ℝ) :=
  univ.image (point z r k)

theorem mesh_subset (z : I → ℝ) (hr : 0 < r) (k : ℕ) :
    ∀ x ∈ mesh z r k, x ∈ Cube.cube z r := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  refine Cube.mem_box.mpr fun a => ?_
  have hv : ((v a).val : ℝ) ≤ 2^k := by exact_mod_cast Nat.le_of_lt_succ (v a).isLt
  have hb := (div_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*r))
  have hn : 0 ≤ 2*r*(v a).val / (2:ℝ)^k := by positivity
  unfold point
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mesh_count (hij : i < j) (z : Point i j g) (r : ℝ) (k : ℕ) :
    ((mesh z r k).card : ℝ) ≤ (2:ℝ)^dimension ℓ g * exp (dimension ℓ g * s k) := by
  have h : (mesh z r k).card ≤ (2^k+1)^(dimension ℓ g) := by
    unfold mesh
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,index_card hij]
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hc
  rw [exp_natCast_mul,exp_s,← mul_pow]
  exact hc.trans (pow_le_pow_left₀ (by positivity)
    (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]) _)

theorem mesh_cover {x z : I → ℝ} (hr : 0 < r) (hx : x ∈ Cube.cube z r) (k : ℕ) :
    ∃ y ∈ mesh z r k, dist y x ≤ 2*r*spacing k := by
  have h₀ : (0:ℝ) < 2^k := by positivity
  let u a := (x a - (z a-r)) * (2:ℝ)^k / (2*r)
  have hu (a : I) : 0 ≤ u a ∧ u a ≤ 2^k := by
    have hl : z a-r ≤ x a := hx.1 a
    have hh : x a ≤ z a+r := hx.2 a
    unfold u
    refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hl) h₀.le) (by positivity),
      (div_le_iff₀ (by positivity)).mpr ?_⟩
    rw [mul_comm _ (2*r)]
    exact mul_le_mul_of_nonneg_right (by linarith) h₀.le
  let v : I → Fin (2^k+1) := fun a => ⟨⌊u a⌋₊,Nat.lt_succ_of_le
    (by exact_mod_cast (Nat.floor_le (hu a).1).trans (hu a).2)⟩
  refine ⟨point z r k v,mem_image.mpr ⟨v,mem_univ _,rfl⟩,?_⟩
  rw [spacing, ← div_eq_mul_inv,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  intro a
  have h1 := (le_div_iff₀ (by positivity : 0 < 2*r)).mp (Nat.floor_le (hu a).1)
  have h2 := (div_lt_iff₀ (by positivity : 0 < 2*r)).mp (Nat.lt_floor_add_one (u a))
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  simp only [point,v]
  constructor <;> field_simp <;> linarith

theorem admissible (e : Limits h δ T δ₀ B₀ B₁ B₂) (hx : x ∈ Cube.cube z r) :
    Admissible P.η u B₀ (triple P x) := by
  have ht : |(h.pop 1 x).triple.2.2| ≤ u := by
    rw [h.triples hx]
    exact (h.member x hx).bounds.2.le
  have hm := (h.pop 1 x).moments.admissible (B := B₀) e.box_pos (by rw [h.eta]; exact e.box) ht
    (by rw [Population.graph_level]; exact e.graph _ _)
  rwa [h.eta,h.triples hx] at hm

theorem cube_close [NeZero ℓ] (e : Limits h δ T δ₀ B₀ B₁ B₂) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ Cube.cube z r, ∀ k : ℕ, ∃ y ∈ mesh z r k,
      cubeGap P y x ≤ D * spacing k := by
  have hs : ContDiffOn ℝ ∞ (triple P) (Cube.cube z r) :=
    fun x hx => (smooth_triple P (h.member x hx).regular).contDiffWithinAt
  obtain ⟨L,hL⟩ := hs.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  obtain ⟨C,hC,hp⟩ := profile_lipschitz (ℓ := ℓ) e.box_pos e.box_le h.high
    (e.mid.trans (e.upper.trans e.sub))
  have hr := h.radius
  refine ⟨C*((L:ℝ)+1)*(2*r),by positivity,?_⟩
  intro x hx k
  obtain ⟨y,hy,hd⟩ := mesh_cover hr hx k
  have hy' := mesh_subset z hr k y hy
  refine ⟨y,hy,?_⟩
  have hm := hp P.η P.η _ _ e.box e.box (admissible e hx) (admissible e hy')
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hm
  have hdist := hL.dist_le_mul x hx y hy'
  rw [dist_comm x y] at hdist
  refine hm.trans ((mul_le_mul_of_nonneg_left hdist hC.le).trans ?_)
  rw [mul_assoc (C * _),mul_assoc C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hd dist_nonneg (by positivity)) hC.le

end GraphClustering.Early
end
