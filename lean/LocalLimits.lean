module

public import LocalAtom
public import Mathlib.Data.Fintype.CardEmbedding

/-! Summing a marked pattern over all injective placements. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open GraphClustering.Degree
open scoped Topology Classical

namespace GraphClustering.LocalLaw

theorem line_simple (j : ℕ) : Simple (line j) := by
  intro e he he'
  obtain ⟨i, _, rfl⟩ := mem_image.mp he
  obtain ⟨k, _, h⟩ := mem_image.mp he'
  have hf := congrArg (fun u => u.1.val) h
  have hs := congrArg (fun u => u.2.val) h
  simp only [Prod.fst_swap, Prod.snd_swap, Fin.val_castSucc, Fin.val_succ] at hf hs
  omega

theorem line_card (j : ℕ) : (line j).card = j := by
  unfold line
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro i k h
  exact Fin.castSucc_injective _ (congrArg Prod.fst h)

theorem placement_ratio (m : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial m : ℝ) / (n:ℝ)^m) atTop (𝓝 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (m:ℝ)
    have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub h).mul ih
    rw [sub_zero, one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn.le, pow_succ]
    field_simp

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ} {δ R τ : ℝ} {η : Param ℓ}

def KernelLimit (η : Param ℓ) (τ : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Finset (V × V)}, Simple E →
    ∀ (d : V → ℕ) (x : V → Label ℓ), ∃ r : ℕ → ℝ,
      Tendsto r atTop (𝓝 (limitMass η τ E d x)) ∧
      ∀ᶠ n in atTop, ∀ f : V ↪ Fin n, (n:ℝ)^E.card *
        jointAvg η τ (fun z g => if z ∘ f = x ∧ occurs E d f g then 1 else 0) = r n

private theorem labels_sum {n : ℕ} (E : Finset (V × V)) (d : V → ℕ)
    (f : V ↪ Fin n) (F : (V → Label ℓ) → ℝ) :
    jointAvg η τ (fun z g => (if occurs E d f g then 1 else 0) * F (z ∘ f)) =
      ∑ x : V → Label ℓ, jointAvg η τ
        (fun z g => if z ∘ f = x ∧ occurs E d f g then 1 else 0) * F x := by
  unfold jointAvg edgeAvg
  simp only [sum_mul, mul_assoc]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum, sum_comm]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro g _
  rw [← mul_sum, sum_eq_single (z ∘ f)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

theorem pattern_limit (hk : KernelLimit η τ)
    (E : Finset (V × V)) (hE : Simple E) (d : V → ℕ) (F : (V → Label ℓ) → ℝ)
    (m : ℕ) (hm : E.card + m = Fintype.card V) :
    Tendsto (fun n : ℕ => (∑ f : V ↪ Fin n, jointAvg η τ
      (fun z g => (if occurs E d f g then 1 else 0) * F (z ∘ f))) / (n:ℝ)^m)
      atTop (𝓝 (∑ x, limitMass η τ E d x * F x)) := by
  choose r hr h using hk hE d
  have ht := (placement_ratio (Fintype.card V)).mul
    (tendsto_finsetSum univ (fun x _ => (hr x).mul_const (F x)))
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_all.mpr h, eventually_gt_atTop 0] with n hn hn'
  have he (f : V ↪ Fin n) :
      jointAvg η τ (fun z g => (if occurs E d f g then 1 else 0) * F (z ∘ f)) =
        (∑ x, r x n * F x) / (n:ℝ)^E.card := by
    rw [labels_sum, eq_div_iff (by positivity), sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← hn x f]
    ring
  simp_rw [he]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    ← hm, pow_add]
  ring

theorem single_limit (hk : KernelLimit η τ) (a : Atom)
    (F : (Fin (a.1+1) → Label ℓ) → ℝ) :
    Tendsto (fun n : ℕ => (∑ f : Place a n, jointAvg η τ (fun z g => hit a f g * F (z ∘ f))) / n)
      atTop (𝓝 (∑ x, limitMass η τ (line a.1) a.2 x * F x)) := by
  simpa only [pow_one, hit] using pattern_limit hk (line a.1) (line_simple _) a.2 F 1
    (by rw [line_card, Fintype.card_fin])

end GraphClustering.LocalLaw
end
