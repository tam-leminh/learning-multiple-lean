module

public import PathTreeTermEnds
public import PathTreeSignExact

/-! The tilted product of Bernoulli indicators after averaging the
edges in (45). Account for both missing edges and the trace factors. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree
open Endpoint

variable {ℓ n j : ℕ} {η : Param ℓ} {δ R H B K : ℝ} {e f : Candidate}

def tilt (trace : Bool) (p : EdgeAt j → ℝ) (F : Flags j → ℝ) : ℝ :=
  (if trace then ∏ a, (1-p a) else 1) *
    ∑ b, (∏ a, coin (1-p a) (b a)) * F b

private theorem correction (p : EdgeAt j → ℝ) (h : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hu : ∀ a, p a ≤ K/n) (s : Finset (EdgeAt j)) :
    1 - (∏ a ∈ s, (1-p a)) ≤ (s.card:ℝ) * (K / n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hv := prod_le_one₀ (s := s) (f := fun a => 1-p a)
      (fun a _ => sub_nonneg.mpr (h a).2) (fun a _ => sub_le_self _ (h a).1)
    have hv' := mul_le_of_le_one_right (h a).1 hv
    rw [prod_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    linarith only [ih,hv',hu a]

private theorem tilted_test (trace : Bool) (p : EdgeAt j → ℝ)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (hu : ∀ a, p a ≤ K/n)
    (F : Flags j → ℝ) (hF : ∀ b, |F b| ≤ H) :
    |tilt trace p F - F (fun _ => true)| ≤ 3 * H * (j:ℝ) * (K/n) := by
  let w (b : Flags j) := ∏ a, coin (1-p a) (b a)
  let b₀ : Flags j := fun _ => true
  let t := if trace then ∏ a, (1-p a) else 1
  have h₀ : 0 ≤ H := (abs_nonneg _).trans (hF b₀)
  have hw (b : Flags j) : 0 ≤ w b := by
    refine prod_nonneg fun a _ => ?_
    unfold coin
    split
    · exact sub_nonneg.mpr (hp a).2
    · simpa using (hp a).1
  have hs : ∑ b, w b = 1 :=
    product_total (w := fun a => coin (1-p a)) (fun _ => coin_total _)
  have hwb : w b₀ = ∏ a, (1-p a) := by simp [w,b₀,coin]
  have hwb' : w b₀ ≤ 1 := by
    rw [hwb]
    exact prod_le_one₀ (fun a _ => sub_nonneg.mpr (hp a).2)
      (fun a _ => sub_le_self _ (hp a).1)
  have ht : w b₀ ≤ t ∧ t ≤ 1 := by
    unfold t
    split
    · exact ⟨hwb.le,hwb.ge.trans hwb'⟩
    · exact ⟨hwb',le_rfl⟩
  have hB : |(∑ b, w b * F b) - F b₀| ≤ (1 - w b₀) * (2 * H) := by
    rw [show (∑ b, w b * F b) - F b₀ = ∑ b, w b * (F b - F b₀) by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]]
    rw [← sum_erase_add _ _ (mem_univ b₀), sub_self, mul_zero, add_zero]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ b ∈ univ.erase b₀, w b * (2 * H) := sum_le_sum fun b _ => by
        rw [abs_mul,abs_of_nonneg (hw b)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (by rw [two_mul]; exact add_le_add (hF b) (hF b₀))) (hw b)
      _ = _ := by rw [← sum_mul,sum_erase_eq_sub (mem_univ b₀),hs]
  have hC : 1 - w b₀ ≤ (j:ℝ) * (K/n) := by
    rw [hwb]
    simpa only [card_univ,Fintype.card_coe,line_card] using correction p hp hu univ
  have hD : |t-1| ≤ 1 - w b₀ := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact sub_le_sub_left ht.1 _
  let A := ∑ b, w b * F b
  change |t * A - F b₀| ≤ _
  rw [show t * A - F b₀ = (t - 1) * F b₀ + t * (A - F b₀) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul,abs_of_nonneg ((hw b₀).trans ht.1)]
  refine (add_le_add (mul_le_mul hD (hF b₀) (abs_nonneg _) (sub_nonneg.mpr hwb'))
    ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hB)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hC h₀]

def tiltCost (δ R H : ℝ) := 3 * H^4 * cap δ R

theorem tilt_error [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (trace : Bool) (p : EdgeAt (j+1) → ℝ)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (hu : ∀ a, p a ≤ cap δ R/n)
    (x : Fin (j+2) → Fin ℓ) :
    |tilt trace p (poisson η e f x) - poissonFactor η e f j x| ≤
      tiltCost δ R H * ((j:ℝ)+2) / n := by
  rw [← poisson_full]
  refine (tilted_test trace p hp hu _ (poisson_bound hδ hη he hf x)).trans ?_
  have hc := cap_pos hδ hη
  unfold tiltCost
  push_cast
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end GraphClustering.Path.Tree
end

