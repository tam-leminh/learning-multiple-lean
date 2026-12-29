module

public import EarlyBins

/-! Locate the maximum in an interval of width η. An early winning path forces an observable score and all the late restrictions in the same bin. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}


def bins (η K : ℝ) : Finset ℕ := Icc 3 ⌊K/η⌋₊

def left (η : ℝ) (i : ℕ) := i * η

theorem left_range (hη : 0 < η) {i : ℕ} (hi : i ∈ bins η K) :
    3*η ≤ left η i ∧ left η i ≤ K := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hx := Nat.floor_pos.mp (show 0 < ⌊K/η⌋₊ by omega)
  exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hη.le,
    (le_div_iff₀ hη).mp ((Nat.cast_le.mpr h2).trans (Nat.floor_le (zero_le_one.trans hx)))⟩

theorem bin_exists (hη : 0 < η) {x : ℝ} (hx : x ∈ Set.Ico (3*η) (K-η)) :
    ∃ i ∈ bins η K, left η i ≤ x ∧ x < left η i + η := by
  have h1 := hx.1
  have h2 := hx.2
  have h0 : 0 ≤ x := by linarith
  have ha : (3:ℝ) ≤ x/η := (le_div_iff₀ hη).mpr h1
  have hu := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (x/η))
  exact ⟨⌊x/η⌋₊,mem_Icc.mpr ⟨Nat.le_floor (by norm_num; exact ha),
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hη.le)⟩,
    (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg h0 hη.le)),by unfold left; linarith⟩

theorem entry_le {i j k : ℕ} (hk : k ∈ Icc i j) (x : ℕ → ℝ) : x k ≤ maximum i j x := by
  have h := mem_Icc.mp hk
  rw [maximum_eq (h.1.trans h.2)]
  exact le_sup' x hk

theorem max_hit {J : ℕ} (x : ℕ → ℝ) (h0 : x 0 = 0) (hp : 0 < maximum 0 J x) :
    ∃ j ∈ Icc 1 J, maximum 0 J x = x j := by
  rw [maximum_eq (Nat.zero_le J)] at hp ⊢
  obtain ⟨j,hj,he⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr (Nat.zero_le J)) x
  have hne : j ≠ 0 := by rintro rfl; rw [he,h0] at hp; exact (lt_irrefl _) hp
  exact ⟨j,mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne,(mem_Icc.mp hj).2⟩,he⟩

theorem locate (J : ℕ) (α : ℝ) (hη : 0 < η) (ha : 4*η ≤ a)
    (hs : 0 < sigma m T) (x : ℕ → ℝ) (h0 : x 0 = 0)
    (h : maximum (lowerSplit α T+1) J x + a*sigma m T < maximum 0 (lowerSplit α T) x)
    (hr : maximum 0 (lowerSplit α T) x / sigma m T ∈ Set.Ico (3*η) (K-η)) :
    ∃ i ∈ bins η K,
      (∀ j ∈ Icc 1 J, x j ≤ cutoff m α T (left η i) η K j) ∧
      ∃ j ∈ Icc 1 (lowerSplit α T), left η i * sigma m T ≤ x j := by
  obtain ⟨i,hi,hlo,hhi⟩ := bin_exists hη hr
  have h₁ := (le_div_iff₀ hs).mp hlo
  have h₂ := (div_lt_iff₀ hs).mp hhi
  have h₃ := (div_lt_iff₀ hs).mp hr.2
  have h₄ := mul_le_mul_of_nonneg_right ha hs.le
  have h₅ : 0 < η*sigma m T := mul_pos hη hs
  have hp := (lt_div_iff₀ hs).mp ((by positivity : 0 < 3*η).trans_le hr.1)
  rw [zero_mul] at hp
  obtain ⟨k,hk,he⟩ := max_hit x h0 hp
  refine ⟨i,hi,?_,k,hk,h₁.trans he.le⟩
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  rw [cutoff,ite_eq_right (by omega)]
  split
  next hle =>
    exact (entry_le (mem_Icc.mpr ⟨Nat.zero_le j,hle⟩) x).trans (by linarith)
  next hgt =>
    have hgt' : j ∈ Icc (lowerSplit α T+1) J := mem_Icc.mpr ⟨by omega,hj'⟩
    exact (entry_le hgt' x).trans (by linarith)

end GraphClustering.Early
end
