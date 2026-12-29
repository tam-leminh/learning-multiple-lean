module

public import PathTreeTermTilt
public import PathTreeSign

/-! Uniform geometric control of the two endpoint losses in the
open-path estimate. The estimates remain valid at zero interaction. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree
open Endpoint

variable {ℓ n j : ℕ} {η : Param ℓ} {δ R H B τ q : ℝ} {e f : Candidate}

def edgeP (η : Param ℓ) (n : ℕ) (x : Fin (j+1) → Fin ℓ) (a : EdgeAt j) : ℝ :=
  η.2 (x a.val.1) * η.2 (x a.val.2) / mean η / n

theorem edgeP_range [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (hn : cap δ R ≤ n)
    (x : Fin (j+1) → Fin ℓ) (a : EdgeAt j) :
    0 < edgeP η n x a ∧ edgeP η n x a ≤ 1/2 ∧ edgeP η n x a ≤ cap δ R / n := by
  have hm : δ ≤ mean η := calc
    _ = ∑ i, η.1 i * δ := by rw [← sum_mul,hη.total,one_mul]
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hη.rate i) (hδ.le.trans (hη.weight i))
  have hn' := (cap_pos hδ hη).trans_le hn
  have hR : 0 ≤ R := (hδ.le.trans (hη.rate 0)).trans (hη.rate_le _)
  have hr (i : Fin ℓ) := hδ.trans_le (hη.rate i)
  have hu : η.2 (x a.val.1) * η.2 (x a.val.2) / mean η ≤ cap δ R / 2 := by
    calc
      _ ≤ R^2 / δ := div_le_div₀ (sq_nonneg _)
        (by rw [sq]; exact mul_le_mul (hη.rate_le _) (hη.rate_le _) (hr _).le hR)
        hδ hm
      _ = (2 * R^2 / δ) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
  refine ⟨div_pos (div_pos (mul_pos (hr _) (hr _)) (mean_pos hδ hη)) hn',?_,?_⟩
  · rw [edgeP, div_le_iff₀ hn']
    linarith only [hu,hn]
  · apply div_le_div_of_nonneg_right _ hn'.le
    linarith only [hu,cap_pos hδ hη]

def proxy (f : Candidate) (q : ℝ) : Candidate := { f with t := max |f.t| q }

theorem proxy_control (hq : 0 < q) (hq₁ : q ≤ 1) (hqB : cg η * q^2 ≤ B)
    (hf : MainControlled η H B f) : MainControlled η H B (proxy f q) := by
  refine ⟨hf.g_le,hf.h_le,?_,?_⟩
  · rw [proxy,abs_of_nonneg (hq.le.trans (le_max_right _ _))]
    exact max_le hf.t_le hq₁
  · simp only [proxy]
    rcases le_total q |f.t| with h|h
    · rw [max_eq_left h,sq_abs]
      exact hf.subcritical
    rw [max_eq_right h]
    exact hqB

def gain (trace : Bool) (e f : Candidate) : ℝ :=
  e.t * (if trace then f.t else 1)

theorem lost_powers (trace : Bool) (hτ : trace = false → f.t = τ)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hf : MainControlled η H B f) (j : ℕ) :
    |gain trace e f|^(j+1) * (if trace then 1 else |τ|^(j+1-2)) ≤
      |e.t * (proxy f q).t|^(j+1) / q ^ 2 := by
  let u := max |f.t| q
  have hu : 0 ≤ u := hq.le.trans (le_max_right _ _)
  have hu₁ : u ≤ 1 := max_le hf.t_le hq₁
  have hq₂ : q ^ 2 ≤ u^2 := pow_le_pow_left₀ hq.le (le_max_right _ _) _
  have huf : |f.t| ≤ u := le_max_left _ _
  rw [le_div_iff₀ (pow_pos hq _), abs_mul (e.t), mul_pow, proxy, abs_of_nonneg hu]
  cases trace
  · simp only [gain,Bool.false_eq_true,ite_false,mul_one,← hτ rfl,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) huf _) hq₂
      (sq_nonneg _) (pow_nonneg hu _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one hu hu₁ (by omega)
  · simp only [gain,ite_true,mul_one,abs_mul,mul_pow]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hq.le hq₁)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) huf _) (by positivity))

end GraphClustering.Path.Tree
end

