module

public import NetAxes

/-! Separation on level sets, classified by a largest partial derivative and its sign. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


theorem cone_sum {ι : Type} {S : Finset ι} {p : ι} {w x y : ι → ℝ} (hp : p ∈ S)
    (hw : ∀ i ∈ S, |w i| ≤ |w p|) (hs : 0 ≤ s)
    (hu : ∀ i ∈ S, i ≠ p → |y i - x i| ≤ s)
    (hd : S.card*s ≤ |y p - x p|) (hz : 0 ≤ w p * (y p - x p)) :
    0 ≤ ∑ i ∈ S, w i * (y i - x i) := by
  let H := fun i => w i * (y i - x i)
  have he : ∑ i ∈ S.erase p, -(|w p| * s) ≤ ∑ i ∈ S.erase p, H i := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi',hi''⟩ := mem_erase.mp hi
    have hb : |H i| ≤ |w p| * s := by
      unfold H
      rw [abs_mul]
      exact mul_le_mul (hw i hi'') (hu i hi'' hi') (abs_nonneg _) (abs_nonneg _)
    exact (abs_le.mp hb).1
  have hq : ((S.erase p).card:ℝ) * s ≤ |y p - x p| :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_erase_le)) hs).trans hd
  have hf := mul_le_mul_of_nonneg_left hq (abs_nonneg (w p))
  rw [← abs_mul,abs_of_nonneg hz] at hf
  rw [sum_const,nsmul_eq_mul] at he
  change 0 ≤ ∑ i ∈ S, H i
  rw [← sum_erase_add S H hp]
  change 0 ≤ (∑ i ∈ S.erase p, H i) + w p * (y p - x p)
  linarith only [he,hf]

def Dominates (η : Param ℓ) (g : Given) (e : Triple ℓ) (p : Axis ℓ) (b : Bool) :=
  p ∈ axes ℓ g ∧ (∀ i ∈ axes ℓ g, |gradient η g e i| ≤ |gradient η g e p|) ∧
    (if b then 0 ≤ gradient η g e p else gradient η g e p ≤ 0)

theorem dominant (hℓ : 2 ≤ ℓ) (η : Param ℓ) (g : Given) (e : Triple ℓ) :
    ∃ p b, Dominates η g e p b := by
  obtain ⟨p,hp,hh⟩ := exists_max_image _ (fun i => |gradient η g e i|) (axes_nonempty hℓ g)
  rcases le_total 0 (gradient η g e p) with h|h
  · exact ⟨p,true,hp,hh,h⟩
  · exact ⟨p,false,hp,hh,h⟩

structure Layer (η : Param ℓ) (g : Given) (e f : Triple ℓ) (r : ℝ) : Prop where
  interaction : g 0 = true → e.2.2 = f.2.2
  strength : g 1 = true → |cost η e - cost η f| ≤ r
  moment : g 2 = true → |root η e - root η f| ≤ r

omit [NeZero ℓ] in
theorem Layer.symm (h : Layer η g e f r) : Layer η g f e r :=
  ⟨fun ht => (h.interaction ht).symm,fun hν => by rw [abs_sub_comm]; exact h.strength hν,
    fun hr => by rw [abs_sub_comm]; exact h.moment hr⟩

theorem Range.corrected (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e)
    (hf : Valid η τ₀ τ B f) (hl : Layer η g e f r) (hr : 0 ≤ r)
    (hh : 0 ≤ ∑ i ∈ axes ℓ g, gradient η g e i * (val f i - val e i)) :
    -(pivotBound δ R B * r) ≤ linear η e f := by
  rw [linear_axes h.pos h.box he hf g]
  apply le_add_of_nonneg_of_le hh
  refine (abs_le.mp ?_).1
  rw [abs_mul,coeffR]
  split
  · rename_i hg
    exact mul_le_mul (h.pivot he) (hl.symm.moment hg) (abs_nonneg _)
      (pivot_pos h.pos (h.pos.trans_le (h.mean.1.trans h.mean.2)) h.limit).le
  rw [abs_zero,zero_mul]
  exact mul_nonneg (pivot_pos h.pos (h.pos.trans_le (h.mean.1.trans h.mean.2)) h.limit).le hr

def thick (δ R τ₀ B c K : ℝ) :=
  √((1+pivotBound δ R B) * K / curvature δ τ₀ c)

theorem Range.thickness (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e)
    (hf : Valid η τ₀ τ B f) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (ht : g 0 = true) (hv : g 1 = true) (hl : Layer η g e f (K*s^2))
    (hh : 0 ≤ ∑ i ∈ axes ℓ g, gradient η g e i * (val f i - val e i)) :
    blockDist e f ≤ thick δ R τ₀ B c K * s := by
  have ha := h.tangent he f
  rw [hl.interaction ht,show energy η f.2.2 f = cost η f by rfl] at ha
  have hb := h.corrected he hf hl (by positivity) hh
  have hc := (abs_le.mp (hl.symm.strength hv)).2
  have hpos := curvature_pos h.pos h.weak h.coercive.positive
  unfold thick
  rw [← sqrt_sq hs,← sqrt_mul (by
    have := pivot_pos h.pos (h.pos.trans_le (h.mean.1.trans h.mean.2)) h.limit
    positivity),div_mul_eq_mul_div]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hpos]
  linarith only [ha,hb,hc]

variable {p : Axis ℓ} {sign : Bool}


theorem orient (ha : if sign then 0 ≤ a else a ≤ 0)
    (hb : if sign then 0 ≤ b else b ≤ 0) (x y : ℝ) (h0 : ¬0 ≤ a * (y-x)) :
    0 ≤ b * (x-y) := by
  cases sign
  · simp only [Bool.false_eq_true,ite_false] at ha hb
    exact mul_nonneg_of_nonpos_of_nonpos hb
      (sub_nonpos.mpr (le_of_not_gt (fun h' =>
        h0 (mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr h'.le)))))
  simp only [ite_true] at ha hb
  exact mul_nonneg hb (sub_nonneg.mpr (le_of_not_gt fun h' =>
    h0 (mul_nonneg ha (sub_nonneg.mpr h'.le))))

theorem Range.cone (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e)
    (hf : Valid η τ₀ τ B f) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (ht : g 0 = true) (hv : g 1 = true) (hl : Layer η g e f (K*s^2))
    (he' : Dominates η g e p sign) (hf' : Dominates η g f p sign)
    (hu : ∀ i ∈ (axes ℓ g).erase p, |val f i - val e i| ≤ s)
    (hd : (axes ℓ g).card*s ≤ |val f p - val e p|) :
    blockDist e f ≤ thick δ R τ₀ B c K * s := by
  by_cases h0 : 0 ≤ gradient η g e p * (val f p - val e p)
  · exact h.thickness he hf hs hK ht hv hl
      (cone_sum he'.1 he'.2.1 hs (fun i hi hne => hu i (mem_erase.mpr ⟨hne,hi⟩)) hd h0)
  have h1 := orient he'.2.2 hf'.2.2 _ _ h0
  rw [abs_sub_comm] at hd
  rw [blockDist,dist_comm]
  exact h.thickness hf he hs hK ht hv hl.symm
    (cone_sum hf'.1 hf'.2.1 hs (fun i hi hne => by
      rw [abs_sub_comm]; exact hu i (mem_erase.mpr ⟨hne,hi⟩)) hd h1)

end GraphClustering.CandidateNet
end
