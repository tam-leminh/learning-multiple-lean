module

public import GraphInputsProfile
public import MatrixSearchGeneralBound
public import ReplicateScores

/-! The observed contexts, the shifted feature samples and the measurable search in Appendix I.
Lists use the first degree fit and each matrix uses its own fit. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphSearch

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle MatrixSearch GraphInputs

variable {ℓ m n p : ℕ} [NeZero ℓ] {F : Classes ℓ} {B₁ B₂ C K A l α δ : ℝ}
variable {P : Population ℓ} {ξ : Param ℓ} {g : Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}

abbrev Context (m n ℓ : ℕ) := Fin m → Graph n × (Fin n → Fin ℓ)
abbrev Obs (m n p ℓ : ℕ) := Context m n ℓ × ArrayData m n p

def context (vs : Fin m → PairTest.Vertex n ℓ) : Context m n ℓ := fun i => (vs i).1.2

def features (ν : ℝ) (vs : Fin m → PairTest.Vertex n ℓ) (ws : Fin m → Fin p → ℝ)
    (z : ScaleData.Sample m n p) : ArrayData m n p :=
  fun i => WithLp.toLp 2 fun ij => z i ij +
    Cycle.shift (cycleScale (Fin n) (Fin p)) ν (GraphInputs.X (vs i))
      (GraphInputs.direction (ws i)) ij.1 ij.2

def observe (ν : ℝ) (vs : Fin m → PairTest.Vertex n ℓ) (ws : Fin m → Fin p → ℝ)
    (z : ScaleData.Sample m n p) : Obs m n p ℓ := (context vs, features ν vs ws z)

def fitFirst [NeZero m] (F : Classes ℓ) (x : Context m n ℓ) :=
  CandidateNet.fit F (x 0).1

def usable (F : Classes ℓ) (B₂ : ℝ) (x : Context m n ℓ) (e : Triple ℓ) : Prop :=
  ∀ i, 0 < Path.Z (rawMatrix F B₂ (x i).1 (x i).2 e)

def entries [NeZero m] (S : Setup F B₁) (B₂ : ℝ) (g : Given) (a : CandidateNet.Info)
    (x : Context m n ℓ) (j : ℕ) : Finset (Triple ℓ) :=
  (S.net n (fitFirst F x) g a j).filter (usable F B₂ x)

def value (F : Classes ℓ) (B₂ : ℝ) (x : Context m n ℓ)
    (j : ℕ) (e : Triple ℓ) (y : ArrayData m n p) :=
  Replicate.score (fun i => operator (matrix F B₂ (x i).1 (x i).2 e)) j y

def report [NeZero m] (F : Classes ℓ) (x : Context m n ℓ)
    (_ : ℕ) (e : Triple ℓ) (_ : ArrayData m n p) := Degree.covariance (fitFirst F x) e

def estimate [NeZero m] (S : Setup F B₁) (B₂ : ℝ) (g : Given) (a : CandidateNet.Info)
    (Y : Obs m n p ℓ) : ℝ :=
  General.answer m (searchHorizon n) (entries S B₂ g a Y.1)
    (value F B₂ Y.1) (report F Y.1) Y.2

theorem measurable_estimate [NeZero m] (S : Setup F B₁) (B₂ : ℝ) (g : Given)
    (a : CandidateNet.Info) :
    Measurable (estimate (m := m) (n := n) (p := p) S B₂ g a) := by
  apply measurable_from_prod_countable_right
  intro x
  exact General.measurable_answer m (searchHorizon n) (entries S B₂ g a x)
    (V := value F B₂ x) (T := report F x) (fun _ _ => Replicate.mscore _ _)
    (fun _ _ => measurable_const)

omit [NeZero ℓ] in
theorem measurable_observe (ν : ℝ) :
    Measurable (fun u : ((Fin m → PairTest.Vertex n ℓ) × (Fin m → Fin p → ℝ)) ×
      ScaleData.Sample m n p => observe ν u.1.1 u.1.2 u.2) := by
  unfold observe context features
  refine Measurable.prodMk (Measurable.of_eval fun i => by fun_prop) ?_
  refine Measurable.of_eval fun i => (WithLp.measurable_toLp 2 _).comp ?_
  refine Measurable.of_eval fun ij => ?_
  simp only [Cycle.shift, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    GraphInputs.X, Path.vertexSignal, Path.signal, GraphInputs.direction]
  have hs : Measurable (fun b : Bool => if b then (1:ℝ) else -1) := measurable_of_countable _
  have hb : Measurable (fun u : ((Fin m → PairTest.Vertex n ℓ) × (Fin m → Fin p → ℝ)) ×
      ScaleData.Sample m n p => if ((u.1.1 i).1.1 ij.1).2 then (1:ℝ) else -1) :=
    hs.comp (by fun_prop)
  fun_prop

omit [NeZero ℓ] in
theorem measurable_sample (ν : ℝ) (vs : Fin m → PairTest.Vertex n ℓ)
    (ws : Fin m → Fin p → ℝ) : Measurable (observe ν vs ws) := by
  exact (measurable_observe ν).comp (measurable_prodMk_left (x := (vs, ws)))

omit [NeZero ℓ] in
theorem observed_matrix (ν : ℝ) (vs : Fin m → PairTest.Vertex n ℓ)
    (ws : Fin m → Fin p → ℝ) (z : ScaleData.Sample m n p) (i : Fin m) :
    noiseMatrix ((features ν vs ws z i).ofLp) =
      noiseMatrix (z i) + Cycle.shift (cycleScale (Fin n) (Fin p)) ν
        (GraphInputs.X (vs i)) (GraphInputs.direction (ws i)) := rfl

theorem entries_exact [NeZero m]
    (hq : Quality S n P (fitFirst F (context vs)) g C l)
    (h : ∀ i, Control F B₁ B₂ P (fitFirst F (context vs)) (vs i) (ws i) l K)
    {j : ℕ} (hj : j ≤ searchHorizon n) :
    entries S B₂ g (supplied g P) (context vs) j =
      S.net n (fitFirst F (context vs)) g (supplied g P) j := by
  apply filter_eq_self.mpr
  intro e he i
  exact (h i).positive e _ (.inr ⟨rfl, hq.usable j hj e he⟩)

theorem value_eq
    (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) l K) (j : ℕ) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) (z : ScaleData.Sample m n p) :
    value F B₂ (context vs) j e (features P.ν vs ws z) =
      ScaleData.candidate (GraphInputs.family h e he) j z := by
  unfold value Replicate.score ScaleData.candidate
  refine sum_congr rfl fun i _ => ?_
  rw [entries_operator, observed_matrix]
  rfl

end GraphClustering.GraphSearch
end
