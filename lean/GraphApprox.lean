module

public import GraphApproxBase
public import GraphSearch

/-! Measurable color-coded search and its conditional error bound with arbitrary supplied colors. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphApprox

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle MatrixSearch GraphInputs GraphSearch

variable {ℓ m n p R : ℕ} [NeZero ℓ] {F : Classes ℓ} {B₁ B₂ C K A l α δ : ℝ}
variable {P : Population ℓ} {ξ : Param ℓ} {g : Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}
variable {colors : Fin m → Colors n B₂ R}

def usable (F : Classes ℓ) (B₂ : ℝ) (colors : Fin m → Colors n B₂ R) (x : Context m n ℓ) (e : Triple ℓ) : Prop :=
  ∀ i, 0 < Path.Z (rawMatrix F B₂ (colors i) (x i).1 (x i).2 e)

def entries [NeZero m] (S : Setup F B₁) (B₂ : ℝ) (g : Given) (a : CandidateNet.Info)
    (colors : Fin m → Colors n B₂ R)
    (x : Context m n ℓ) (j : ℕ) : Finset (Triple ℓ) :=
  (S.net n (fitFirst F x) g a j).filter (usable F B₂ colors x)

def value (F : Classes ℓ) (B₂ : ℝ) (colors : Fin m → Colors n B₂ R) (x : Context m n ℓ)
    (j : ℕ) (e : Triple ℓ) (y : ArrayData m n p) :=
  Replicate.score (fun i => operator (matrix F B₂ (colors i) (x i).1 (x i).2 e)) j y

def estimate [NeZero m] (S : Setup F B₁) (B₂ : ℝ) (g : Given) (a : CandidateNet.Info)
    (colors : Fin m → Colors n B₂ R)
    (Y : Obs m n p ℓ) : ℝ :=
  General.answer m (searchHorizon n) (entries S B₂ g a colors Y.1)
    (value F B₂ colors Y.1) (report F Y.1) Y.2

theorem measurable_estimate [NeZero m] (S : Setup F B₁) (B₂ : ℝ) (g : Given)
    (a : CandidateNet.Info)
    (colors : Fin m → Colors n B₂ R) :
    Measurable (estimate (m := m) (n := n) (p := p) S B₂ g a colors) := by
  apply measurable_from_prod_countable_right
  intro x
  exact General.measurable_answer m (searchHorizon n) (entries S B₂ g a colors x)
    (V := value F B₂ colors x) (T := report F x) (fun _ _ => Replicate.mscore _ _)
    (fun _ _ => measurable_const)

theorem entries_exact [NeZero m]
    (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) (colors i) l K)
    {j : ℕ} (hj : j ≤ searchHorizon n) :
    entries S B₂ g (supplied g P) colors (context vs) j =
      S.net n (fitFirst F (context vs)) g (supplied g P) j := by
  apply filter_eq_self.mpr
  intro e he i
  exact (h i).positive e _ (.inr ⟨rfl, hq.usable j hj e he⟩)

theorem value_eq
    (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) (colors i) l K) (j : ℕ) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) (z : ScaleData.Sample m n p) :
    value F B₂ colors (context vs) j e (features P.ν vs ws z) =
      ScaleData.candidate (family h e he) j z := by
  unfold value Replicate.score ScaleData.candidate
  refine sum_congr rfl fun i _ => ?_
  rw [entries_operator, observed_matrix]
  rfl

theorem measurable_with_colors [NeZero m] (S : Setup F B₁) (B₂ : ℝ) (g : Given)
    (a : CandidateNet.Info) :
    Measurable (fun v : (Fin m → Colors n B₂ R) × Obs m n p ℓ =>
      estimate S B₂ g a v.1 v.2) :=
  measurable_from_prod_countable_right fun _ => measurable_estimate _ _ _ _ _

variable [NeZero m]

def referenceData (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) (colors i) l K) (i : Fin m) :
    ScaleData n p :=
  let a := H F B₂ (colors i) (vs i) P.triple
  have ht : Entry F B₁ P ξ P.η P.triple := Or.inl ⟨rfl, rfl⟩
  ⟨a, a, GraphInputs.X (vs i), GraphInputs.direction (ws i), P.ν, P.strength.le,
   (h i).symm _ _ ht, (h i).symm _ _ ht, (h i).second _ _ ht, (h i).second _ _ ht⟩

def allData (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) (colors i) l K) (e : Triple ℓ) :
    Fin m → ScaleData n p :=
  if he : Valid ξ (F.weak/2) F.strong B₁ e then family h e he else referenceData h

def plan (S : Setup F B₁) (g : Given)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) (colors i) l K) :
    General.Setup (Triple ℓ) (ArrayData m n p) m n p where
  entries := entries S B₂ g (supplied g P) colors (context vs)
  score := value F B₂ colors (context vs)
  report := report F (context vs)
  observe := features P.ν vs ws
  dist _ e := CandidateNet.gap P.η P.triple (fitFirst F (context vs)) e
  overlap _ e := affinity P (fitFirst F (context vs)) e
  truth := P.covariance
  G i := H F B₂ (colors i) (vs i) P.triple
  A _ := allData h

theorem plan_error (S : Setup F B₁) (g : Given)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) (colors i) l K) (t : ℝ) :
    (plan S g h).error t =
      {z | t < |estimate S B₂ g (supplied g P) colors (observe P.ν vs ws z) - P.covariance|} := rfl

theorem plan_entries (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) (colors i) l K)
    {j : ℕ} (hj : j ∈ Icc 1 (searchHorizon n)) :
    (plan S g h).entries j = S.net n (fitFirst F (context vs)) g (supplied g P) j :=
  entries_exact hq h (mem_Icc.mp hj).2

theorem plan_usable (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) (colors i) l K)
    {j : ℕ} (hj : j ∈ Icc 1 (searchHorizon n)) {e : Triple ℓ} (he : e ∈ (plan S g h).entries j) :
    Valid (fitFirst F (context vs)) (F.weak/2) F.strong B₁ e := by
  rw [plan_entries hq h hj] at he
  exact hq.usable j (mem_Icc.mp hj).2 e he

theorem plan_detects (hα : α < 1) (hr : WindowBounds S n l K C)
    (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) (colors i) l K) :
    (plan S g h).detects (2 * S.targetRate C) α (clock l n) := by
  intro z j hj e he hbad
  rw [plan_entries hq h hj] at he
  exact far hq (hr.noise.trans (scale_le_cutoff hr.positive hr.clock hα))
    (mem_Icc.mp hj).2 he hbad

theorem plan_conditional
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) (colors i) l K)
    (S : Setup F B₁) (g : Given) (j : ℕ) (e : Triple ℓ)
    (he : Valid (fitFirst F (context vs)) (F.weak/2) F.strong B₁ e) :
    let s := plan S g h
    s.value j e = ScaleData.candidate (s.A j e) j ∧
    (∀ i, (s.A j e i).G = s.G i) ∧
    (∀ i, (s.A j e i).Accurate (s.overlap j e) (√l) (K * Path.scale n)) ∧
    ∀ h ≤ j, ∀ i, Diag.Hyp (4^j) K (log n) (ScaleData.coordinates (4^h) (s.A j e) i) := by
  dsimp only
  have ha : (plan S g h).A j e = family h e he := by
    change allData h e = _
    rw [allData, dite_eq_left he]
  rw [ha]
  exact ⟨funext (value_eq h j e he), fun _ => rfl, fun i => (h i).accurate e he,
    fun k _ => hyp h e he j k⟩

theorem plan_verified (hr : WindowBounds S n l K C)
    (hP : P ∈ F.atLevel l) (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) (colors i) l K) :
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
  · intro j hj r hR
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

variable {levels : ℕ → ℝ}

/-- Fixed auxiliary types enter the context along with the graphs. The draws satisfying the
uniform error bound can depend on that context. The conditional law is over feature noise. -/
theorem conditional_bound (S : Setup F B₁) (B₂ : ℝ) (g : Given)
    (hm : m = 2 * dimension ℓ g) (hC : 1 ≤ C) (hK : 1 ≤ K) (hA : 0 < A)
    (hw : Window levels A) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {p : ℕ} [NeZero p] (P : Population ℓ),
      P ∈ F.atLevel (levels n) →
      ∀ (vs : Fin m → PairTest.Vertex n ℓ) (ws : Fin m → Fin p → ℝ)
        {R : ℕ} (colors : Fin m → Colors n B₂ R),
      let ξ := CandidateNet.fit F (vs 0).1.2.1
      Quality S n P ξ g C (levels n) →
      (∀ i, Prepared F B₁ B₂ P ξ (vs i) (ws i) (levels n) K) →
      (∀ i, Accurate F B₂ (vs i) (colors i)) →
      (ScaleData.law m n p).real
        {z | exp (-α * clock (levels n) n) <
          |estimate S B₂ g (supplied g P) colors (observe P.ν vs ws z) - P.covariance|} <
        (2 / π) * arcsin √α + δ := by
  have hQ := mul_pos (show (0:ℝ) < 2 by norm_num) (targetRate_pos S hC)
  have hK' : 1 ≤ K+1 := hK.trans (le_add_of_nonneg_right zero_le_one)
  have hb := General.search_bound (NeZero.pos m) hm hw.1 hK' (factor_lower S g) hQ hα hα' hδ
  filter_upwards [hb, window_bounds S C hK' hA hw,
    Path.Approx.small_eventually (floorNorm_pos F) K] with n hn hr hs
  intro p _ P hP vs ws R colors ξ hq hd hc
  have hh := fun i => (hd i).control_approx hs (hc i)
  have hv := plan_verified hr hP (g := g) (vs := vs) (ws := ws) hq hh
  have ht := plan_detects hα' hr (g := g) (vs := vs) (ws := ws) hq hh
  exact hn (plan S g hh) P.triple hv ht

end GraphClustering.GraphApprox
end
