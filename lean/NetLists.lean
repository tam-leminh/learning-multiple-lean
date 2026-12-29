module

public import NetSetup

/-! The list size bound is deterministic. Coverage and target accuracy need only a good first degree fit. -/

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


/-- Counts and boundedness, for every input and every search scale. -/
structure Packed (S : Setup F B) (n : ℕ) (ξ : Param ℓ) (g : Given) (p : Info) : Prop where
  box : InBox (F.δ/2) (F.R+1) ξ
  usable : ∀ j ≤ searchHorizon n, ∀ f ∈ S.net n ξ g p j, Valid ξ (F.weak/2) F.strong B f
  bounded : ∀ j ≤ searchHorizon n, ∀ f ∈ S.net n ξ g p j, |Degree.covariance ξ f| ≤ 3
  total : ∀ j ≤ searchHorizon n,
    ((S.net n ξ g p j).card:ℝ) ≤ countFactor ℓ g 4 * (1/spacing j)^(dimension ℓ g)
  localCount : ∀ j ≤ searchHorizon n, ∀ r ≥ spacing j, ∀ z : Coord → ℝ,
    Summable (fun i => z i^2) →
    ((ball ξ (S.net n ξ g p j) z r).card:ℝ) ≤
      countFactor ℓ g (S.V*2) * (r/spacing j)^(dimension ℓ g)

/-- Both conclusions hold on the same event across all scales. -/
structure Quality (S : Setup F B) (n : ℕ) (P : Population ℓ) (ξ : Param ℓ)
    (g : Given) (C l : ℝ) : Prop extends Packed S n ξ g (supplied g P) where
  fitted : dist ξ P.η ≤ C*noise n
  target : ∀ j ≤ searchHorizon n, ∀ f ∈ S.net n ξ g (supplied g P) j,
    |Degree.covariance ξ f - P.covariance| ≤ S.targetRate C * (gap P.η P.triple ξ f + noise n)
  cover : ∀ j ≤ last l n, ∃ f ∈ S.net n ξ g (supplied g P) j,
      gap P.η P.triple ξ f ≤ S.coverRate * spacing j

theorem Setup.packed (S : Setup F B) (h : S.prepared n C l)
    (hξ : InBox (F.δ/2) (F.R+1) ξ) (g : Given) (p : Info) :
    Packed S n ξ g p := by
  have hx := S.range hξ
  have h' : Ready ℓ n (F.δ/2) (F.R+1) (F.weak/2) F.strong F.limit B S.U C l := h
  have hsel (j) (hj : j ≤ searchHorizon n) :
      Selected ξ (F.weak/2) F.strong B g (spacing j) S.width S.separation (S.net n ξ g p j) :=
    hx.selected h'.accurate (h'.mesh.trans (h'.slack j hj).1) (spacing_pos j).le
      (zero_le_one.trans S.diameter)
  refine ⟨hξ,fun j hj => (hsel j hj).valid,
    fun j hj e he => ((hsel j hj).valid e he).bounded hx.pos hξ,?_,?_⟩
  · exact fun j hj => hx.total F.size S.lip.le S.smooth (spacing_pos j) (spacing_le j)
      S.thickness (hsel j hj)
  exact fun j hj _ hr z hz => hx.profile_count F.size S.lip.le S.smooth S.factor S.profiles
    (spacing_pos j) (spacing_le j) S.thickness (hsel j hj) hr z hz

theorem Setup.quality (S : Setup F B) (h : S.prepared n C l)
    (hC : 1 ≤ C) (hJ : last l n ≤ searchHorizon n) (hP : P ∈ F.atLevel l)
    (hξ : InBox (F.δ/2) (F.R+1) ξ) (hd : dist ξ P.η ≤ C*noise n) (g : Given) :
    Quality S n P ξ g C l := by
  have hp := original F hP
  have hx := S.range hξ
  have he := hp.valid hx.pos hx.weak S.lower.le
  have hU := zero_le_one.trans S.control
  have hV := zero_le_one.trans S.factor
  have h' : Ready ℓ n (F.δ/2) (F.R+1) (F.weak/2) F.strong F.limit B S.U C l := h
  have hh := S.packed h hξ g (supplied g P)
  refine ⟨hh,hd,?_,?_⟩
  · intro j hj f hf
    have hgap : 0 ≤ gap P.η P.triple ξ f := sqrt_nonneg _
    have ht := target_error S.control S.stats S.profiles hx.strong hp.box hξ he (hh.usable j hj f hf)
    rw [abs_sub_comm,← P.covariance_eq,Setup.targetRate,mul_assoc (S.U*S.V),mul_add C]
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hU hV))
    rw [dist_comm,add_comm]
    exact add_le_add (le_mul_of_one_le_left hgap hC) hd
  intro j hj
  have hj' := h'.slack j (hj.trans hJ)
  exact (h'.close hd).cover hp hx S.lower.le hU S.stats S.lip.le S.smooth hV S.profiles
    h'.accurate (h'.level.trans_eq hP.2.2.symm) (by rw [hP.2.2]; exact hj'.2 hj)
    hj'.1 (spacing_pos j) (spacing_le j) g (zero_le_one.trans S.diameter)

end GraphClustering.CandidateNet
end
