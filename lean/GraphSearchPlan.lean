module

public import GraphSearchWindow

/-! Embedding the fitted search in the conditional cycle-score comparison.
The reference law supplies matrices outside the selected lists. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphSearch

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle MatrixSearch GraphInputs

variable {ℓ m n p : ℕ} [NeZero ℓ] {F : Classes ℓ} {B₁ B₂ C K A l α δ : ℝ}
variable {P : Population ℓ} {ξ : Param ℓ} {g : Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}
variable [NeZero m]

def referenceData (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) l K) (i : Fin m) :
    ScaleData n p :=
  let a := H F B₂ (vs i) P.triple
  have ht : Entry F B₁ P ξ P.η P.triple := Or.inl ⟨rfl, rfl⟩
  ⟨a, a, GraphInputs.X (vs i), GraphInputs.direction (ws i), P.ν, P.strength.le,
   (h i).symm _ _ ht, (h i).symm _ _ ht, (h i).second _ _ ht, (h i).second _ _ ht⟩

def allData (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) l K) (e : Triple ℓ) :
    Fin m → ScaleData n p :=
  if he : Valid ξ (F.weak/2) F.strong B₁ e then GraphInputs.family h e he else referenceData h

def plan (S : Setup F B₁) (g : Given)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) l K) :
    General.Setup (Triple ℓ) (ArrayData m n p) m n p where
  entries := entries S B₂ g (supplied g P) (context vs)
  score := value F B₂ (context vs)
  report := report F (context vs)
  observe := features P.ν vs ws
  dist _ e := CandidateNet.gap P.η P.triple (fitFirst F (context vs)) e
  overlap _ e := affinity P (fitFirst F (context vs)) e
  truth := P.covariance
  G i := H F B₂ (vs i) P.triple
  A _ := allData h

theorem plan_error (S : Setup F B₁) (g : Given)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) l K) (t : ℝ) :
    (plan S g h).error t =
      {z | t < |estimate S B₂ g (supplied g P) (observe P.ν vs ws z) - P.covariance|} := rfl

theorem plan_entries (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) l K)
    {j : ℕ} (hj : j ∈ Icc 1 (searchHorizon n)) :
    (plan S g h).entries j = S.net n (fitFirst F (context vs)) g (supplied g P) j :=
  entries_exact hq h (mem_Icc.mp hj).2

theorem plan_usable (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) l K)
    {j : ℕ} (hj : j ∈ Icc 1 (searchHorizon n)) {e : Triple ℓ} (he : e ∈ (plan S g h).entries j) :
    Valid (fitFirst F (context vs)) (F.weak/2) F.strong B₁ e := by
  rw [plan_entries hq h hj] at he
  exact hq.usable j (mem_Icc.mp hj).2 e he

theorem plan_detects (hα : α < 1) (hr : WindowBounds S n l K C)
    (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) l K) :
    (plan S g h).detects (2 * S.targetRate C) α (clock l n) := by
  intro z j hj e he hbad
  rw [plan_entries hq h hj] at he
  exact far hq (hr.noise.trans (scale_le_cutoff hr.positive hr.clock hα))
    (mem_Icc.mp hj).2 he hbad

theorem plan_conditional
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) l K)
    (S : Setup F B₁) (g : Given) (j : ℕ) (e : Triple ℓ)
    (he : Valid (fitFirst F (context vs)) (F.weak/2) F.strong B₁ e) :
    let s := plan S g h
    s.value j e = ScaleData.candidate (s.A j e) j ∧
    (∀ i, (s.A j e i).G = s.G i) ∧
    (∀ i, (s.A j e i).Accurate (s.overlap j e) (√l) (K * Path.scale n)) ∧
    ∀ h ≤ j, ∀ i, Diag.Hyp (4^j) K (log n) (ScaleData.coordinates (4^h) (s.A j e) i) := by
  dsimp only
  have ha : (plan S g h).A j e = GraphInputs.family h e he := by
    change allData h e = _
    rw [allData, dite_eq_left he]
  rw [ha]
  exact ⟨funext (value_eq h j e he), fun _ => rfl, fun i => (h i).accurate e he,
    fun k _ => GraphInputs.hyp h e he j k⟩

theorem plan_verified (hr : WindowBounds S n l K C)
    (hP : P ∈ F.atLevel l) (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) l K) :
    General.Verified (plan S g h) (dimension ℓ g) (last l n)
      (factor S g) K (√l) (K * Path.scale n) := by
  have ht : Entry F B₁ P (fitFirst F (context vs)) P.η P.triple :=
    Or.inl ⟨rfl, rfl⟩
  have hj := last_search hr.positive hr.clock
  refine ⟨hj, ?_, ?_, (h 0).aspect, fun i => (h i).symm _ _ ht,
    fun i => (h i).second _ _ ht, fun i => (h i).fourth _ _ ht,
    mul_nonneg (zero_le_one.trans (h 0).large) (scale_pos hr.positive).le,
    fun j hj => hr.cutoff j (mem_Icc.mp hj).2,
    fun j hj => hr.near j (mem_Icc.mp hj).2, ?_, ?_⟩
  · intro j hj'
    have hwin := mem_Icc.mpr ⟨(mem_Icc.mp hj').1, (mem_Icc.mp hj').2.trans hj⟩
    rw [plan_entries hq h hwin]
    exact cover hq (mem_Icc.mp hj').2
  · intro j hj R hR
    rw [plan_entries hq h hj]
    exact count hP hq (mem_Icc.mp hj).2 hR
  · intro j hj e he
    have hv := plan_usable hq h hj he
    have ho := hr.overlap P hP _ hq.box hq.fitted e hv
    have hd := affinity_identity S hP hq.box hv
    refine ⟨sqrt_nonneg _, ?_, ho.1, ho.2, hd⟩
    change CandidateNet.gap P.η P.triple (fitFirst F (context vs)) e ≤ 2
    nlinarith only [hd, ho.1]
  · exact fun j hj e he => plan_conditional h S g j e (plan_usable hq h hj he)

end GraphClustering.GraphSearch
end
