module

public import NetLists
public import UniformFitJoint
public import ReplicateHorizon

/-! The joint list guarantee for the finite arithmetic degree estimator on the first graph. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.Replicate GraphClustering.Cycle GraphClustering.Inference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}
variable {B₀ l : ℝ}
variable {F : Classes ℓ} {j : ℕ} {p : Info} {levels : ℕ → ℝ} {A : ℝ}


def fit (F : Classes ℓ) (x : Graph n) : Param ℓ :=
  UniformFit.fit F.δ F.R n (histogram ℓ x)

theorem fit_box (F : Classes ℓ) (_hn : 0 < n) (x : Graph n) :
    InBox (F.δ/2) (F.R+1) (fit F x) := by
  obtain ⟨η,hη⟩ := F.nonempty
  exact (NetFit.fit_spec F.positive (limits F).1 (UniformFit.mesh_pos n) (histogram ℓ x) (F.box _ hη)).1

def Setup.failure (S : Setup F B) (n : ℕ) (P : Population ℓ) (C l : ℝ) :=
  {x : Graph n | ¬ ∀ g : Given, Quality S n P (fit F x) g C l}

theorem Setup.failure_measurable (S : Setup F B) (P : Population ℓ) (n : ℕ) (C l : ℝ) :
    MeasurableSet (S.failure n P C l) := (Set.toFinite _).measurableSet

def Setup.guarantee (S : Setup F B) (n : ℕ) (C l : ℝ) :=
  (∀ (x : Graph n) (g : Given) (p : Info), Packed S n (fit F x) g p) ∧
  ∀ P ∈ F.atLevel l,
    graphAvg P.η P.τ (Set.indicator (S.failure n P C l) (fun _ => 1)) ≤ C/(n:ℝ)

theorem Setup.list_law (S : Setup F B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (levels : ℕ → ℝ) (A : ℝ), 0 < A → Window levels A →
    ∀ᶠ n in atTop, S.guarantee n C (levels n) := by
  obtain ⟨C,hC,hfit⟩ := UniformFit.fit_tail (ℓ := ℓ) F.positive (limits F).1 1 zero_lt_one
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro levels A hA hw
  filter_upwards [hfit,S.ready hw hA (le_max_right C 1),eventually_gt_atTop 0,
    (clock_inf hw.1).eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*F.R^2/F.δ))]
      with n hf h hn ht hs
  refine ⟨fun x => S.packed h (fit_box F hn x),?_⟩
  intro P hp
  have hη := F.box _ hp.1
  have hb := hf P.η P.τ hη P.interaction.le
  rw [Real.rpow_neg_one,← div_eq_mul_inv] at hb
  refine le_trans ?_ (hb.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
  apply graph_mono F.positive hη P.interaction.le hs
  intro x
  split_ifs with hbad
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have hdist := (paramDistance_bounds (fit F x) P.η).1.trans (le_of_not_gt hbad)
  have hclose : dist (fit F x) P.η ≤ max C 1 * noise n :=
    hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
  have hall : x ∉ S.failure n P (max C 1) (levels n) :=
    fun hn' => hn' (S.quality h (le_max_right _ _) (last_search hn ht) hp (fit_box F hn x) hclose)
  exact (Set.indicator_of_notMem hall _).le

end GraphClustering.CandidateNet
end
