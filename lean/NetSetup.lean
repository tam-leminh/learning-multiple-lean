module

public import NetScales
public import InferenceClass

/-! Class-dependent constants for the list algorithm. They are fixed before the level or the observations. -/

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


theorem limits (F : Classes ℓ) : F.δ ≤ F.R ∧ F.weak < F.strong ∧ 0 < F.limit := by
  obtain ⟨η,hη⟩ := F.nonempty
  have he := F.box η hη
  have ht := (F.start η hη).trans_lt (F.width η hη)
  have hh := F.weak_pos.trans ht
  exact ⟨(he.rate 0).trans (he.rate_le 0),ht.trans_le (F.stop η hη),
    (mul_pos (cg_pos F.positive he) (pow_pos hh 2)).trans_le (F.subcritical η hη)⟩

omit [NeZero ℓ] in
theorem original (F : Classes ℓ) (h : P ∈ F.atLevel l) :
    Feasible P (F.δ/2) (F.R+1) (F.weak/2) F.strong F.limit := by
  have h' := F.box _ h.1
  have hd := F.positive
  refine ⟨?_,?_,h.2.1.2.trans (F.stop _ h.1),P.graph_level.symm.trans_le
    (F.graph_bound h.1 h.2.1.2)⟩
  · exact ⟨fun i => (half_le_self hd.le).trans (h'.weight i),h'.weight_le,h'.total,
      fun i => (half_le_self hd.le).trans (h'.rate i),
      fun i => (h'.rate_le i).trans (le_add_of_nonneg_right zero_le_one),
      fun i j hij => (add_le_add_right (half_le_self hd.le) _).trans (h'.gap i j hij)⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (F.start _ h.1).trans h.2.1.1

structure Setup (F : Classes ℓ) (B : ℝ) where
  c : ℝ
  L : ℝ
  U : ℝ
  V : ℝ
  lower : F.limit < B
  upper : B < 1
  positive : 0 < c
  form : ∀ η : Param ℓ, InBox (F.δ/2) (F.R+1) η → Coercive η c
  lip : 0 < L
  smooth : LipschitzCost ℓ (F.δ/2) (F.R+1) F.strong B L
  control : 1 ≤ U
  stats : Stable ℓ (F.δ/2) (F.R+1) U
  factor : 1 ≤ V
  profiles : Geometry ℓ (F.δ/2) (F.R+1) (F.weak/2) F.strong B V

theorem setup (F : Classes ℓ) (hB : F.limit < B) (hB' : B < 1) : Nonempty (Setup F B) := by
  have hδ := half_pos F.positive
  have hR := (half_le_self F.positive.le).trans
    ((limits F).1.trans (le_add_of_nonneg_right zero_le_one))
  have ht := (half_le_self F.weak_pos.le).trans (limits F).2.1.le
  obtain ⟨c,hc,hq⟩ := coercive ℓ hδ (F.R+1)
  obtain ⟨L,hL,hs⟩ := lipschitz_cost ℓ hδ hR F.strong_lt hB'
  obtain ⟨U,hU,hu⟩ := stable ℓ hδ (F.R+1)
  obtain ⟨V,hV,hv⟩ := geometry ℓ hδ hR (half_pos F.weak_pos) ht F.strong_lt hB'
  exact ⟨⟨c,L,U,V,hB,hB',hc,hq,hL,hs,hU,hu,hV,hv⟩⟩

def Setup.radius (S : Setup F B) := margin (F.R+1) B S.L S.U
def Setup.width (S : Setup F B) := 2*(S.radius+1)
def Setup.separation (S : Setup F B) :=
  diameter ℓ (F.δ/2) (F.R+1) (F.weak/2) B S.c S.width S.L
def Setup.coverRate (S : Setup F B) := S.V*(4*S.U+1+S.separation)
def Setup.targetRate (S : Setup F B) (C : ℝ) := S.U*S.V*C

def Setup.net (S : Setup F B) (n : ℕ) (ξ : Param ℓ) (g : Given) (p : Info) (j : ℕ) :=
  candidates n ξ (F.weak/2) F.strong B g p S.radius S.separation (spacing j)

def Setup.prepared (S : Setup F B) (n : ℕ) (C l : ℝ) :=
  Ready ℓ n (F.δ/2) (F.R+1) (F.weak/2) F.strong F.limit B S.U C l

omit [NeZero ℓ] in
theorem Setup.range (S : Setup F B) (hξ : InBox (F.δ/2) (F.R+1) ξ) :
    Range ξ (F.δ/2) (F.R+1) (F.weak/2) F.strong B S.c :=
  ⟨half_pos F.positive,hξ,half_pos F.weak_pos,F.strong_lt,S.upper,S.form _ hξ⟩

omit [NeZero ℓ] in
theorem Setup.diameter (S : Setup F B) : 1 ≤ S.separation := diameter_one

omit [NeZero ℓ] in
theorem Setup.thickness (S : Setup F B) : 0 ≤ S.width :=
  mul_nonneg (by norm_num) (add_nonneg
    (margin_nonneg S.lip.le (zero_le_one.trans S.control)) zero_le_one)

theorem Setup.ready (S : Setup F B) (hw : Window levels A) (hA : 0 < A) (hC : 1 ≤ C) :
    ∀ᶠ n in atTop, S.prepared n C (levels n) :=
  hw.ready ℓ hA hC (half_pos F.positive) (F.R+1) S.U
    (half_pos F.weak_pos) F.strong_lt S.lower S.upper

end GraphClustering.CandidateNet
end
