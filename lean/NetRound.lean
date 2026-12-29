module

public import NetGrid

/-! One-sided rounding towards the moment cone and towards zero in the graph coordinate. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}


theorem round_up (hn : 0 < n) (ha : 0 ≤ a) (ha' : a ≤ 2) :
    ∃ i : Fin (2*n+1), a ≤ (i:ℝ)/n ∧ (i:ℝ)/n ≤ 2 ∧ dist ((i:ℝ)/n) a ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : ⌈a*n⌉₊ ≤ 2*n := Nat.ceil_le.mpr (by
    push_cast
    exact mul_le_mul_of_nonneg_right ha' hp.le)
  let i : Fin (2*n+1) := ⟨_,Nat.lt_succ_of_le ht⟩
  have hl : a ≤ (i:ℝ)/n := (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  refine ⟨i,hl,(div_le_iff₀ hp).mpr (by exact_mod_cast ht),?_⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add,
    div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',add_comm (1:ℝ)]
  exact (Nat.ceil_lt_add_one (mul_nonneg ha hp.le)).le

theorem round_down {m : ℕ} (hn : 0 < n) (ha : 0 ≤ a) (ha' : a*n ≤ (m:ℝ)) :
    ∃ i : Fin (m+1), 0 ≤ (i:ℝ)/n ∧ (i:ℝ)/n ≤ a ∧ dist ((i:ℝ)/n) a ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let i : Fin (m+1) := ⟨⌊a*n⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le ha')⟩
  have hl : (i:ℝ)/n ≤ a := (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg ha hp.le))
  refine ⟨i,by positivity,hl,?_⟩
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add,
    ← add_div,le_div_iff₀ hp,add_comm]
  exact (Nat.lt_floor_add_one _).le

omit [NeZero ℓ] in
theorem round_graph (hn : 0 < n) (P : Population ℓ) :
    ∃ b : Bool, ∃ i : Fin (n+1),
      let x := if b then (i:ℝ)/n else -((i:ℝ)/n)
      |x| ≤ |P.τ| ∧ dist x P.τ ≤ 1/(n:ℝ) := by
  obtain ⟨i,hi,hu,hd⟩ := round_down hn (abs_nonneg P.τ)
    (mul_le_of_le_one_left (Nat.cast_nonneg n) P.interaction.le)
  rcases le_total 0 P.τ with ht|ht
  · refine ⟨true,i,?_,?_⟩
    · exact (abs_of_nonneg hi).trans_le hu
    · rwa [abs_of_nonneg ht] at hd
  · refine ⟨false,i,?_,?_⟩
    · exact (abs_neg _).trans_le ((abs_of_nonneg hi).trans_le hu)
    · rw [abs_of_nonpos ht,← dist_neg_neg,neg_neg] at hd
      exact hd

omit [NeZero ℓ] in
theorem loading (P : Population ℓ) (i : Fin ℓ) :
    P.triple.1 i ≤ 2 ∧ P.triple.1 i ≤ 2 * P.triple.2.1 i := by
  have hi : Integrable (fun x : ℝ => x) (P.b i) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 2 ?_
    filter_upwards [P.support i] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hs : Integrable Real.sqrt (P.b i) := by
    refine Integrable.of_bound continuous_sqrt.measurable.aestronglyMeasurable 2 ?_
    filter_upwards [P.support i] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [hx.2]⟩
  unfold Population.triple
  constructor
  · simpa using integral_mono_ae hi (integrable_const (μ := P.b i) (2:ℝ))
      ((P.support i).mono fun _ ht => ht.2)
  · rw [← integral_const_mul]
    refine integral_mono_ae hi (hs.const_mul _) ?_
    filter_upwards [P.support i] with x hx
    change x ≤ 2 * √x
    have hh : √x ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [hx.2]⟩
    nlinarith [sqrt_nonneg x, sq_sqrt hx.1]

omit [NeZero ℓ] in
theorem root_half (P : Population ℓ) : 1/2 ≤ root P.η P.triple := by
  have hh : massQ P.η P.triple ≤ 2 * root P.η P.triple := by
    rw [root,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (loading P i).2 (P.positive i).le
  rw [show massQ P.η P.triple = 1 from P.mean_b] at hh
  linarith

structure Raw (w : Triple ℓ) : Prop where
  q_nonneg : ∀ i, 0 ≤ w.1 i
  q_le : ∀ i, w.1 i ≤ 2
  r_nonneg : ∀ i, 0 ≤ w.2.1 i
  r_sq_le : ∀ i, w.2.1 i ^ 2 ≤ w.1 i
  abs_le : |w.2.2| ≤ 1

omit [NeZero ℓ] in
theorem rounded (hn : 0 < n) (g : Given) (he : Admissible P.η τ B P.triple) :
    ∃ i : Index ℓ n, let w := grid g (supplied g P) i
                    Raw w ∧ |w.2.2| ≤ |P.τ| ∧ dist w P.triple ≤ 1/(n:ℝ) := by
  choose u hu hu' hd using fun j => round_up hn (he.q_nonneg j) (loading P j).1
  have ht (j) : P.triple.2.1 j * n ≤ ((2*n:ℕ):ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (he.r_le j) (Nat.cast_nonneg _)
  choose v hv hv' hd' using fun j => round_down hn (he.r_nonneg j) (ht j)
  obtain ⟨b,k,hk,hk'⟩ := round_graph hn P
  let i : Index ℓ n := (u,v,b,k)
  let w := grid g (supplied g P) i
  have hw : |w.2.2| ≤ |P.τ| ∧ dist w.2.2 P.τ ≤ 1/(n:ℝ) := by
    by_cases h : g 0 = true
    · simp only [w,grid,h,supplied,ite_true,le_refl,dist_self,true_and]
      positivity
    simp only [w,grid,h,i]
    exact ⟨hk,hk'⟩
  refine ⟨i,⟨fun j => (he.q_nonneg j).trans (hu j),hu',hv,fun j =>
    (pow_le_pow_left₀ (hv j) (hv' j) 2).trans ((he.r_sq_le j).trans (hu j)),
    hw.1.trans P.interaction.le⟩,hw.1,?_⟩
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_le ((dist_pi_le_iff (by positivity)).mpr hd)
    (max_le ((dist_pi_le_iff (by positivity)).mpr hd') hw.2)

end GraphClustering.CandidateNet
end
