module

public import GraphInputsBase

/-! After changing the degree law a fixed triple can leave the normalized
parameter set. Evaluate the quadratic path coordinates at two opposite
perturbations and their midpoint. The resulting identity reduces the
unnormalized problem to four triples satisfying all the box constraints. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GraphInputs

open Degree LocalLaw PairTest CandidateNet Inference Real Matrix
open scoped RealInnerProductSpace Classical

variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {η ξ θ : Param ℓ} {P : Population ℓ}
  {δ R τ B B₁ B₂ C D c A K b l : ℝ} {e f : Triple ℓ} {v : Vertex n ℓ} {w : Fin p → ℝ}

structure Fixed (e : Triple ℓ) (τ : ℝ) : Prop where
  q : ∀ i, e.1 i ∈ Set.Icc (0:ℝ) 4
  r : ∀ i, e.2.1 i ∈ Set.Icc (0:ℝ) 2
  t : |e.2.2| ≤ τ

omit [NeZero ℓ] in
theorem fixed_of_admissible (h : Admissible η τ B e) : Fixed e τ :=
  ⟨fun i => ⟨h.q_nonneg i,h.q_le i⟩, fun i => ⟨h.r_nonneg i,h.r_le i⟩, h.abs_le⟩

def blend (η : Param ℓ) (e : Triple ℓ) (a : ℝ) : Triple ℓ :=
  (fun i => 1 + (e.1 i - massQ η e) * (a^2/64),
   fun i => 1/2 + e.2.1 i * (a/8), e.2.2)

def anchor (ℓ : ℕ) : Triple ℓ := (fun _ => 1, fun _ => 1/2, 0)

def initial (η : Param ℓ) (e : Triple ℓ) := Path.vector η (Path.fromTriple η e)

omit [NeZero ℓ] in
theorem Fixed.mass (h : Fixed e τ) (hδ : 0 < δ) (hη : InBox δ R η) :
    0 ≤ massQ η e ∧ massQ η e ≤ 4 :=
  weighted_bounds hδ hη (fun i => (h.q i).1) (fun i => (h.q i).2)

omit [NeZero ℓ] in
theorem Fixed.blend_admissible (h : Fixed e τ) (hδ : 0 < δ) (hη : InBox δ R η)
    (hc : cg η * e.2.2^2 ≤ B) {a : ℝ} (ha : |a| ≤ 1) :
    Admissible η τ B (blend η e a) := by
  have ha2 : 0 ≤ a^2/64 ∧ a^2/64 ≤ 1/64 := ⟨by positivity, by
    have hs := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at hs
    linarith⟩
  have hq (i) : (blend η e a).1 i ∈ Set.Icc (3/4:ℝ) 4 := by
    have h₁ : |e.1 i - massQ η e| ≤ 4 := by
      have hm := h.mass hδ hη
      rw [abs_le]
      constructor <;> linarith [(h.q i).1, (h.q i).2]
    have h₂ := mul_le_mul h₁ ha2.2 ha2.1 (by norm_num)
    rw [← abs_of_nonneg ha2.1, ← abs_mul, abs_le] at h₂
    change 3/4 ≤ 1 + (e.1 i - massQ η e) * (a^2/64) ∧
      1 + (e.1 i - massQ η e) * (a^2/64) ≤ 4
    constructor <;> linarith
  have hr (i) : (blend η e a).2.1 i ∈ Set.Icc (1/4:ℝ) (3/4) := by
    have h₁ := mul_le_mul (h.r i).2 ha (abs_nonneg _) (by norm_num)
    rw [← abs_of_nonneg (h.r i).1, ← abs_mul, abs_le] at h₁
    change 1/4 ≤ 1/2 + e.2.1 i * (a/8) ∧ 1/2 + e.2.1 i * (a/8) ≤ 3/4
    constructor <;> linarith
  refine ⟨fun i => (by norm_num : (0:ℝ) ≤ 3/4).trans (hq i).1, fun i => (hq i).2,
    fun i => (by norm_num : (0:ℝ) ≤ 1/4).trans (hr i).1,
    fun i => (hr i).2.trans (by norm_num), ?_, ?_, ?_, h.t, hc⟩
  · intro i
    exact (pow_le_pow_left₀ (le_trans (by norm_num) (hr i).1) (hr i).2 2).trans
      (le_trans (by norm_num) (hq i).1)
  · simp only [blend, mul_add, mul_one, ← mul_assoc, mul_sub, sum_add_distrib, ← sum_mul,
      sum_sub_distrib, hη.total, one_mul, massQ, sub_self, zero_mul, add_zero]
  · have hm := weighted_bounds (u := (blend η e a).2.1) hδ hη
      (fun i => (hr i).1) (fun i => (hr i).2)
    exact le_trans (by norm_num) hm.1

omit [NeZero ℓ] in
theorem anchor_admissible (hη : InBox δ R η) (ht : 0 ≤ τ) (hB : 0 ≤ B) :
    Admissible η τ B (anchor ℓ) := by
  constructor <;> norm_num [anchor, ← sum_mul, hη.total,ht,hB]

theorem Fixed.controlled (h : Fixed e τ) (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1)
    (hc : cg η * e.2.2^2 ≤ B) : Path.MainControlled η 4 B (Path.fromTriple η e) := by
  refine ⟨?_, ?_, h.t.trans hτ.le, hc⟩
  · intro i
    rw [Path.fromTriple, abs_of_nonneg (avg_nonneg hδ hη (fun j => (h.q j).1) i)]
    exact avg_le hδ hη (fun j => (h.q j).2) i
  · intro i
    rw [Path.fromTriple, abs_of_nonneg (avg_nonneg hδ hη (fun j => (h.r j).1) i)]
    exact (avg_le hδ hη (fun j => (h.r j).2) i).trans (by norm_num)

theorem Fixed.eval (h : Fixed e τ) (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1)
    (hB : B < 1) (hc : cg η * e.2.2^2 ≤ B) (i : Coord) :
    initial η e i = Degree.raw η e i := by
  have hs := Path.controlled_summable hδ hη hB (h.controlled hδ hη hτ hc)
  rw [initial, Path.vector, dite_eq_left hs]
  exact congrFun (Path.coordinate_eq η e) i

private theorem blend_avg (hδ : 0 < δ) (hη : InBox δ R η) (e : Triple ℓ) (a : ℝ) (k : ℕ) :
    avg η (blend η e a).1 k = 1 + (avg η e.1 k - massQ η e) * (a^2/64) ∧
    avg η (blend η e a).2.1 k = 1/2 + avg η e.2.1 k * (a/8) := by
  simp only [avg, blend, mul_add, mul_one, ← mul_assoc, mul_sub, sum_add_distrib, ← sum_mul,
    sum_sub_distrib, posterior_sum hδ hη, one_mul, and_self]

theorem Fixed.initial_eq (h : Fixed e τ) (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1)
    (hB : B < 1) (hc : cg η * e.2.2^2 ≤ B) :
    initial η e =
      (32:ℝ) • (initial η (blend η e 1) + initial η (blend η e (-1)) -
        (2:ℝ) • initial η (blend η e 0)) + massQ η e • initial η (anchor ℓ) := by
  have hb (a : ℝ) (ha : |a| ≤ 1) (i : Coord) :
      initial η (blend η e a) i = Degree.raw η (blend η e a) i :=
    (fixed_of_admissible (h.blend_admissible hδ hη hc ha)).eval hδ hη hτ hB hc i
  have hB' := (mul_nonneg (cg_pos hδ hη).le (sq_nonneg _)).trans hc
  have ha := anchor_admissible hη ((abs_nonneg _).trans h.t) hB'
  have hv (i : Coord) : initial η (anchor ℓ) i = Degree.raw η (anchor ℓ) i :=
    (fixed_of_admissible ha).eval hδ hη hτ hB ha.subcritical i
  apply lp.ext
  funext i
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h.eval hδ hη hτ hB hc,
    hb 1 (by norm_num), hb (-1) (by norm_num), hb 0 (by norm_num), hv]
  rcases i with k | ⟨j,k,k'⟩
  · have ha' : avg η (anchor ℓ).1 k = 1 := by
      simp only [anchor, avg, mul_one, posterior_sum hδ hη]
    simp only [Degree.raw, (blend_avg hδ hη e _ _).1,ha']
    ring
  · have ht (a) : (blend η e a).2.2 = e.2.2 := rfl
    have ht' : (anchor ℓ).2.2 = 0 := rfl
    simp only [Degree.raw, (blend_avg hδ hη e _ _).2, ht, ht', zero_pow (Nat.succ_ne_zero _)]
    ring

end GraphClustering.GraphInputs
end
