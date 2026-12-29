module

public import PathTreeTermPower

/-! Reduction of the actual centred tree term to its tilted Poisson
main term. The two missing powers of the interaction are paid for by
a positive lower cutoff q for the comparison candidate. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree
open Endpoint

variable {ℓ n j : ℕ} {η : Param ℓ} {δ R H B τ q : ℝ} {e f : Candidate}

/-- Divide out the edge probabilities already included in labelPathWeight. -/
def edgeValue (η : Param ℓ) (e f : Candidate) (n : ℕ) (τ : ℝ) (trace : Bool)
    (x : Fin (j+2) → Fin ℓ) : ℝ :=
  gain trace e f ^ (j+1) * avg trace (edgeP η n x) τ (actual η e f n τ x) /
    ∏ a, edgeP η n x a

theorem tilted_exact (trace : Bool) (hτ : trace = false → f.t = τ)
    (p : EdgeAt j → ℝ) (hp : ∀ a, 0 < p a) (T : Flags j → ℝ) :
    gain trace e f ^ j * avg trace p τ (fun _ => T) / (∏ a, p a) =
      (e.t * f.t)^j * tilt trace p T := by
  rw [avg_independent, div_eq_iff (prod_pos fun a _ => hp a).ne']
  cases trace <;>
    simp only [gain,tilt,Bool.false_eq_true,ite_true,ite_false,prod_mul_distrib,prod_const,
      card_univ,Fintype.card_coe,line_card, mul_pow]
  · rw [hτ rfl]
    ring
  · ring

def lossCost (δ R H q : ℝ) := 4 * endCost δ R H / q^2

theorem edge_error [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (ht : |τ| ≤ 1) (hn : cap δ R ≤ n) (hj : j+2 ≤ n)
    (trace : Bool) (hτ : trace = false → f.t = τ)
    (hq : 0 < q) (hq₁ : q ≤ 1) (x : Fin (j+2) → Fin ℓ) :
    |edgeValue η e f n τ trace x -
      (e.t * f.t)^(j+1) * tilt trace (edgeP η n x) (poisson η e f x)| ≤
      |e.t * (proxy f q).t|^(j+1) * (lossCost δ R H q * ((j:ℝ)+2) / n) := by
  let p := edgeP η n x
  let T := fun z b => actual η e f n τ x z b - poisson η e f x b
  have hp := edgeP_range hδ hη hn x
  have hP : 0 < ∏ a, p a := prod_pos fun a _ => (hp a).1
  have hA := avg_bound trace (Nat.succ_pos j)
    (p := p) (fun a => ⟨(hp a).1.le,(hp a).2.1⟩) ht T
    (actual_error hδ hη he hf ht hn hj x) (residual_ends η e f n τ x)
  have hs : avg trace p τ (actual η e f n τ x) -
      avg trace p τ (fun _ => poisson η e f x) = avg trace p τ T := by
    simp only [avg,T,mul_sub,sum_sub_distrib,sub_div]
  rw [edgeValue, ← tilted_exact trace hτ p (fun a => (hp a).1),
    ← sub_div, ← mul_sub, hs, abs_div, abs_of_pos hP, abs_mul, abs_pow, div_le_iff₀ hP]
  have hc := cap_pos hδ hη
  have hcost : 0 ≤ endCost δ R H := by unfold endCost; positivity
  refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_
  have hl := lost_powers (e := e) trace hτ hq hq₁ hf j
  have hm := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 4 * (endCost δ R H * ((j:ℝ)+2) / n) * (∏ a, p a) by positivity)
  unfold lossCost
  calc
    _ = (|gain trace e f|^(j+1) * (if trace then 1 else |τ|^(j+1-2))) *
        (4 * (endCost δ R H * ((j:ℝ)+2) / n) * (∏ a, p a)) := by ring
    _ ≤ _ := hm
    _ = _ := by ring

/-- Sum over ordered, injective placements and independent type labels. -/
def lengthTerm (η : Param ℓ) (e f : Candidate) (n : ℕ) (τ : ℝ) (trace : Bool) (j : ℕ) :=
  embeddingFraction n (j+2) *
    ∑ x : Fin (j+2) → Fin ℓ, labelPathWeight η j x * edgeValue η e f n τ trace x

theorem lossCost_nonneg [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) :
    0 ≤ lossCost δ R H q := by
  have hc := cap_pos hδ hη
  unfold lossCost endCost
  positivity

theorem length_error [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (ht : |τ| ≤ 1) (hn : cap δ R ≤ n) (hj : j+2 ≤ n)
    (trace : Bool) (hτ : trace = false → f.t = τ)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hqB : cg η * q^2 ≤ B) :
    |lengthTerm η e f n τ trace j - embeddingFraction n (j+2) * pathTerm η e f j| ≤
      (lossCost δ R H q + tiltCost δ R H) * ((j:ℝ)+2) * B^(j+1) / n := by
  let F (x : Fin (j+2) → Fin ℓ) := tilt trace (edgeP η n x) (poisson η e f x)
  have hc := cap_pos hδ hη
  have hn' : 0 < n := by omega
  have htC : 0 ≤ tiltCost δ R H := by unfold tiltCost; positivity
  have htF (x : Fin (j+2) → Fin ℓ) : |F x - poissonFactor η e f j x| ≤
      tiltCost δ R H * ((j:ℝ)+2) / n := by
    have hp := edgeP_range hδ hη hn x
    exact tilt_error hδ hη he hf trace _ (fun a => ⟨(hp a).1.le,
      (hp a).2.1.trans (by norm_num)⟩) (fun a => (hp a).2.2) x
  have hl := labelledTerm_error hδ hη he hf hn' htC htF
  refine (abs_sub_le _ (labelledTerm η e f n j F) _).trans ?_
  rw [add_mul,add_mul,add_div]
  refine add_le_add ?_ hl
  have hh := embeddingFraction_mem hn' (j+2)
  rw [lengthTerm,labelledTerm,← mul_sub,abs_mul,abs_of_nonneg hh.1,← sum_sub_distrib]
  refine (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hC : 0 ≤ lossCost δ R H q := lossCost_nonneg hδ hη
  calc
    _ ≤ ∑ x : Fin (j+2) → Fin ℓ, |labelPathWeight η j x * (e.t * (proxy f q).t)^(j+1)| *
          (lossCost δ R H q * ((j:ℝ)+2) / n) := by
      refine sum_le_sum fun x _ => ?_
      rw [mul_assoc (labelPathWeight η j x), ← mul_sub, abs_mul,
        abs_mul (labelPathWeight η j x), abs_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (edge_error hδ hη he hf ht hn hj trace hτ hq hq₁ x)
        (abs_nonneg _)
    _ ≤ B^(j+1) * (lossCost δ R H q * ((j:ℝ)+2) / n) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (label_weight_control hδ hη he (proxy_control hq hq₁ hqB hf) j) (by positivity)
    _ = _ := by ring

end GraphClustering.Path.Tree
end

