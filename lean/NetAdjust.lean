module

public import NetRound

/-! Restoring normalized mass on the degree fit, including at the boundary of the moment cone. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}
variable {w : Triple ℓ}


omit [NeZero ℓ] in
theorem Raw.dist_zero (h : Raw w) : dist w 0 ≤ 4 := by
  rw [dist_zero_right,Prod.norm_def,Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_) ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (h.q_nonneg i)]
    exact (h.q_le i).trans (by norm_num)
  · rw [Real.norm_eq_abs,abs_of_nonneg (h.r_nonneg i)]
    nlinarith [(h.r_sq_le i).trans (h.q_le i)]
  rw [Real.norm_eq_abs]
  exact h.abs_le.trans (by norm_num)

omit [NeZero ℓ] in
theorem Raw.adjust_valid (h : Raw w)
    (hz : 1/2 ≤ massQ ξ w) (hz' : massQ ξ w ≤ 2) (hr : 1/4 ≤ root ξ w)
    (ht : τ₀ ≤ |w.2.2|) (ht' : |w.2.2| ≤ τ) (hB : cg ξ * w.2.2^2 ≤ B) :
    Valid ξ τ₀ τ B (adjust ξ w) := by
  let z := massQ ξ w
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hq (i) : w.1 i / z ≤ 4 :=
    (div_le_iff₀ hp).mpr (by change 1/2 ≤ z at hz; linarith [h.q_le i])
  have hs (i) : (w.2.1 i / √z)^2 ≤ w.1 i / z := by
    rw [div_pow,sq_sqrt hp.le]
    exact div_le_div_of_nonneg_right (h.r_sq_le i) hp.le
  refine ⟨⟨fun i => div_nonneg (h.q_nonneg i) hp.le, hq,
    fun i => div_nonneg (h.r_nonneg i) (sqrt_nonneg _), ?_, hs, ?_, ?_, ht', hB⟩,ht⟩
  · intro i
    change w.2.1 i / √z ≤ 2
    nlinarith [(hs i).trans (hq i)]
  · change (∑ i, ξ.1 i * (w.1 i / z)) = 1
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact div_self hp.ne'
  · change 1 / 8 ≤ ∑ i, ξ.1 i * (w.2.1 i / √z)
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [le_div_iff₀ (sqrt_pos.mpr hp)]
    have hu : √z ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,hz'.trans (by norm_num)⟩
    exact le_trans (by linarith : 1/8 * √z ≤ 1/4) hr

omit [NeZero ℓ] in
theorem adjust_dist (hz : 0 < massQ ξ e) (he : Valid ξ τ₀ τ B (adjust ξ e)) :
    dist (adjust ξ e) e ≤ 4 * |massQ ξ e - 1| := by
  let z := massQ ξ e
  change 0 < z at hz
  have aux (x y : ℝ) (hy : 0 < y) (hx₀ : 0 ≤ x / y) (hx : x / y ≤ 4)
      (h : |y - 1| ≤ |z - 1|) : dist (x / y) x ≤ 4 * |z - 1| := by
    rw [Real.dist_eq, show x / y - x = x / y * (1-y) by field_simp,
      abs_mul, abs_of_nonneg hx₀, abs_sub_comm]
    exact mul_le_mul hx h (abs_nonneg _) (by norm_num)
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (by positivity)).mpr ?_)
    (max_le ((dist_pi_le_iff (by positivity)).mpr ?_) ?_)
  · exact fun i => aux _ _ hz (he.q_nonneg i) (he.q_le i) le_rfl
  · intro i
    apply aux _ _ (sqrt_pos.mpr hz) (he.r_nonneg i) ((he.r_le i).trans (by norm_num))
    calc
      _ ≤ |√z - 1| * (√z + 1) := le_mul_of_one_le_right (abs_nonneg _) (by simp)
      _ = _ := by
        rw [← abs_of_pos (by positivity : 0 < √z + 1), ← abs_mul, mul_comm, ← sq_sub_sq,
          sq_sqrt hz.le, one_pow]
  · change dist e.2.2 e.2.2 ≤ _
    rw [dist_self]
    positivity


structure Feasible (P : Population ℓ) (δ R τ₀ τ B₀ : ℝ) : Prop where
  box : InBox δ R P.η
  weak : 2*τ₀ ≤ |P.τ|
  strong : |P.τ| ≤ τ
  level : P.B ≤ B₀

variable {B₀ : ℝ}

omit [NeZero ℓ] in
theorem Feasible.valid (h : Feasible P δ R τ₀ τ B₀) (hδ : 0 < δ)
    (ht : 0 < τ₀) (hB : B₀ ≤ B) : Valid P.η τ₀ τ B P.triple :=
  ⟨P.moments.admissible hδ h.box h.strong (P.graph_level.trans_le (h.level.trans hB)),
    le_trans (by linarith : τ₀ ≤ 2*τ₀) h.weak⟩

structure Close (n : ℕ) (P : Population ℓ) (ξ : Param ℓ) (τ₀ B₀ B U a : ℝ) : Prop where
  size : 0 < n
  mesh : 1/(n:ℝ) ≤ a
  fit : dist ξ P.η ≤ a
  small : a ≤ τ₀
  mass : U*a ≤ 1/4
  level : U*a ≤ B-B₀

omit [NeZero ℓ] in
theorem Close.adjust (h : Close n P ξ τ₀ B₀ B U a) (hp : Feasible P δ R τ₀ τ B₀)
    (hξ : Range ξ δ R τ₀ τ B c) (hB : B₀ ≤ B)
    (hU : 0 ≤ U) (hu : Stable ℓ δ R U)
    (hw : Raw w) (ht : |w.2.2| ≤ |P.τ|) (hd : dist w P.triple ≤ a) :
    1/2 ≤ massQ ξ w ∧ Valid ξ τ₀ τ B (adjust ξ w) ∧
      dist (ξ,adjust ξ w) (P.η,P.triple) ≤ (4*U+1)*a := by
  have he := hp.valid hξ.pos hξ.weak hB
  have hn := hu ξ _ w _ hξ.box hp.box hw.dist_zero (he.dist_zero hξ.strong)
  have hx : dist (ξ,w) (P.η,P.triple) ≤ a := by rw [Prod.dist_eq]; exact max_le h.fit hd
  have hh := mul_le_mul_of_nonneg_left hx hU
  have hm := hn.mass.trans hh
  rw [show massQ P.η P.triple = 1 from P.mean_b] at hm
  have hz := (abs_le.mp (hm.trans h.mass))
  have hl : 1/2 ≤ massQ ξ w := by linarith
  have hr : 1/4 ≤ root ξ w := by
    linarith [(abs_le.mp ((hn.rootDiff.trans hh).trans h.mass)).1,root_half P]
  have hlevel := (abs_le.mp ((hn.level.trans hh).trans h.level)).2
  rw [P.graph_level] at hlevel
  have hl' : τ₀ ≤ |w.2.2| := by
    have hd' : dist w.2.2 P.τ ≤ a := by
      rw [Prod.dist_eq,Prod.dist_eq] at hd
      exact (max_le_iff.mp (max_le_iff.mp hd).2).2
    rw [dist_comm,Real.dist_eq] at hd'
    linarith [hp.weak,h.small,abs_sub_abs_le_abs_sub P.τ w.2.2]
  have hf := hw.adjust_valid (B := B) hl (by linarith) hr hl' (ht.trans hp.strong) (by linarith [hp.level])
  refine ⟨hl,hf,(dist_triangle _ (ξ,w) _).trans ((add_le_add ?_ hx).trans_eq
    (show 4*(U*a)+a = (4*U+1)*a by ring))⟩
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact (adjust_dist (by linarith : 0 < massQ ξ w) hf).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))

end GraphClustering.CandidateNet
end
