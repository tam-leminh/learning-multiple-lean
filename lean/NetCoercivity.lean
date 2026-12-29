module

public import CubeGram
public import CubeVariables

/-! A uniform lower bound on both Gram forms using only the first ℓ positive degrees. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


def box (ℓ : ℕ) (δ R : ℝ) := {η : Param ℓ | InBox δ R η}

omit [NeZero ℓ] in
theorem compact_box (ℓ : ℕ) (δ R : ℝ) : IsCompact (box ℓ δ R) := by
  have he : box ℓ δ R = Set.Icc (fun _ => δ, fun _ => δ) (fun _ => 1, fun _ => R) ∩
      {η : Param ℓ | (∑ i, η.1 i) = 1 ∧ ∀ i j, i < j → η.2 i + δ ≤ η.2 j} := by
    ext η
    exact ⟨fun h => ⟨⟨⟨h.weight,h.rate⟩,h.weight_le,h.rate_le⟩,h.total,h.gap⟩,
      fun ⟨⟨hl,hu⟩,ht,hg⟩ => ⟨hl.1,hu.1,ht,hl.2,hu.2,hg⟩⟩
  rw [he]
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop))

def lowerForm (η : Param ℓ) (u : Vec ℓ) :=
  ∑ k ∈ Ico 1 (1+ℓ), min (mass η k) (sizeMass η k) * (avg η u k)^2

theorem lower_positive (hδ : 0 < δ) (hη : InBox δ R η) (hu : u ≠ 0) :
    0 < lowerForm η u := by
  have hx : ∃ k ∈ Ico 1 (1+ℓ), avg η u k ≠ 0 := by
    by_contra! hn
    apply hu
    funext i
    rw [← decodeAvg_eq hδ hη 1 u (fun _ => 0) (fun k hk hl =>
      (hn k (mem_Ico.mpr ⟨hk,hl⟩)).symm) i]
    exact decodeAvg_eq hδ hη 1 0 (fun _ => 0) (by simp [avg]) i
  obtain ⟨k,hk,hx⟩ := hx
  refine sum_pos' (fun j _ => mul_nonneg
    (le_min (mass_pos hδ hη j).le (sizeMass_nonneg hδ hη j)) (sq_nonneg _)) ?_
  exact ⟨k,hk,mul_pos (lt_min (mass_pos hδ hη k)
    (sizeMass_pos hδ hη (mem_Ico.mp hk).1)) (sq_pos_of_ne_zero hx)⟩

theorem cont_sum {ι Y : Type} [TopologicalSpace Y] {y : Y}
    {f : ι → Y → ℝ} (S : Finset ι) (h : ∀ i ∈ S, ContinuousAt (f i) y) :
    ContinuousAt (fun z => ∑ i ∈ S, f i z) y :=
  tendsto_finsetSum S (a := fun i => f i y) h

theorem lower_continuous {z : Param ℓ × Vec ℓ} (hδ : 0 < δ) (hz : InBox δ R z.1) :
    ContinuousAt (fun y : Param ℓ × Vec ℓ => lowerForm y.1 y.2) z := by
  have hm (k : ℕ) : ContinuousAt (fun y : Param ℓ × Vec ℓ => mass y.1 k) z := by
    unfold mass phi
    simp only [div_eq_mul_inv]
    fun_prop
  have hmean : ContinuousAt (fun y : Param ℓ × Vec ℓ => mean y.1) z := by unfold mean; fun_prop
  have hs (k : ℕ) : ContinuousAt (fun y : Param ℓ × Vec ℓ => sizeMass y.1 k) z :=
    (continuousAt_const.mul (hm k)).div hmean (mean_pos hδ hz).ne'
  have hp (k : ℕ) (i : Fin ℓ) :
      ContinuousAt (fun y : Param ℓ × Vec ℓ => posterior y.1 k i) z := by
    have h : ContinuousAt (fun y : Param ℓ × Vec ℓ => y.1.1 i * phi (y.1.2 i) k) z := by
      unfold phi
      simp only [div_eq_mul_inv]
      fun_prop
    exact h.div (hm k) (mass_pos hδ hz k).ne'
  have ha (k : ℕ) : ContinuousAt (fun y : Param ℓ × Vec ℓ => avg y.1 y.2 k) z :=
    cont_sum (f := fun i (y : Param ℓ × Vec ℓ) => posterior y.1 k i * y.2 i) univ fun i _ =>
      (hp k i).mul (by fun_prop)
  exact cont_sum (f := fun k (y : Param ℓ × Vec ℓ) => min (mass y.1 k) (sizeMass y.1 k) * (avg y.1 y.2 k)^2)
    (Ico 1 (1+ℓ)) fun k _ => ((hm k).min (hs k)).mul ((ha k).pow 2)

omit [NeZero ℓ] in
theorem lower_smul (x : ℝ) (η : Param ℓ) (u : Vec ℓ) :
    lowerForm η (x • u) = x^2 * lowerForm η u := by
  rw [lowerForm,lowerForm,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hh : avg η (x • u) k = x * avg η u k := by
    simp only [avg,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]
  rw [hh,mul_pow,mul_left_comm]

theorem lower_uniform (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : Param ℓ, InBox δ R η →
      ∀ u : Vec ℓ, c * ‖u‖^2 ≤ lowerForm η u := by
  let S := box ℓ δ R ×ˢ Metric.sphere (0 : Vec ℓ) 1
  have hc : IsCompact S := (compact_box ℓ δ R).prod (isCompact_sphere _ _)
  have he : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S, c ≤ lowerForm z.1 z.2 := by
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn h
      (f := fun y => lowerForm y.1 y.2)
      (fun y hy => (lower_continuous hδ (R := R) hy.1).continuousWithinAt)
    have hn : ‖z.2‖ = 1 := by simpa using (Metric.mem_sphere.mp hz.2)
    exact ⟨_,lower_positive hδ (R := R) hz.1
      (show z.2 ≠ 0 by intro h'; simp [h'] at hn),fun _ hx => hm hx⟩
  obtain ⟨c,hc',hh⟩ := he
  refine ⟨c,hc',fun η hη u => ?_⟩
  by_cases hu : u = 0
  · simp [hu,lowerForm,avg]
  have hn := norm_pos_iff.mpr hu
  have h := hh (η,‖u‖⁻¹ • u)
    ⟨hη,Metric.mem_sphere.mpr (by simp [norm_smul,hn.ne'])⟩
  dsimp only at h
  rw [lower_smul,inv_pow,← div_eq_inv_mul] at h
  exact (le_div_iff₀ (by positivity)).mp h

theorem lower_gram (hδ : 0 < δ) (hη : InBox δ R η) {w : ℕ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hs : Summable w) (u : Vec ℓ)
    (hm : ∀ k, min (mass η k) (sizeMass η k) ≤ w k) :
    lowerForm η u ≤ gram η w u u := by
  have hh := gram_hasSum hδ hη hw hs u u
  rw [← hh.tsum_eq]
  refine le_trans ?_ (hh.summable.sum_le_tsum (Ico 1 (1+ℓ)) (fun i _ =>
    mul_nonneg (hw _) (mul_self_nonneg _)))
  unfold lowerForm
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hm i) (mul_self_nonneg _)

def vertexQ (η : Param ℓ) := gram η (mass η)
def edgeQ (η : Param ℓ) := gram η (sizeMass η)

structure Coercive (η : Param ℓ) (c : ℝ) : Prop where
  positive : 0 < c
  vertex : ∀ u, c * ‖u‖ ^ 2 ≤ vertexQ η u u
  edge : ∀ u, c * ‖u‖ ^ 2 ≤ edgeQ η u u

theorem coercive (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : Param ℓ, InBox δ R η → Coercive η c := by
  obtain ⟨c,hc,hh⟩ := lower_uniform ℓ hδ R
  refine ⟨c,hc,fun η hη => ⟨hc,fun u => (hh η hη u).trans ?_,fun u => (hh η hη u).trans ?_⟩⟩
  · exact lower_gram hδ hη (fun k => (mass_pos hδ hη k).le) (mass_hasSum hη).summable u
      (fun _ => min_le_left _ _)
  · exact lower_gram hδ hη (sizeMass_nonneg hδ hη) (sizeMass_hasSum hδ hη).summable u
      (fun _ => min_le_right _ _)

end GraphClustering.CandidateNet
end
