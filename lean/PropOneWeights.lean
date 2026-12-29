module

public import Lemma18
public import ReplicateGraphForms
public import ProbeClipBounds

/-! A bounded weight computed from the true graph profile for a fixed supercritical law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {P : Population ℓ}
variable {x : Draw n ℓ} {z : Loads n} {w : E p} {g : Graph n} {u : Fin n → Fin ℓ}
variable {δ R b α C A B B₁ B₂ η D c s ν Λ d ε : ℝ}
variable [NeZero ℓ]


def hit (P : Population ℓ) (n : ℕ) (B₁ B₂ d D c : ℝ) :=
  Path.Basis.walkSuccess P (fun _ => P.η) (n := n) B₁ B₂ 4 d D c

def trueOp (P : Population ℓ) (B₂ : ℝ) (g : Graph n) (u : Fin n → Fin ℓ) :=
  operator (graphMat P B₂ g u)

def score (P : Population ℓ) := √(P.ν^2*P.Phi)

theorem choice_true (hB : P.B < 1) (h₁ : P.B ≤ B₁) :
    ∃ d : ℝ, 0 < d ∧ Path.Basis.Eligible P.η P.η B₁ 4 d (Path.fromTriple P.η P.triple) ∧
    0 < ‖profileVector P‖ := by
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  have ha := P.moments.admissible hδ hη (show |P.triple.2.2| ≤ |P.τ| from le_rfl) P.graph_level.le
  have he := Path.fromTriple_controlled hδ hη P.interaction.le (le_refl 4) ha
  have hh : 0 < ‖profileVector P‖ :=
    (Path.Basis.generating_calibration P hδ hη P.interaction le_rfl hB le_rfl le_rfl).1
  refine ⟨‖profileVector P‖/2,by positivity,⟨⟨he.g_le,he.h_le,he.t_le⟩,?_,?_⟩,hh⟩
  · exact le_of_eq (mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0))
  · rw [min_self]
    exact P.graph_level.trans_le h₁

omit [NeZero ℓ] in
theorem true_law (P : Population ℓ) (n : ℕ) :
    Path.Basis.walkLaw P (fun _ : Graph n => P.η) = Empirical.law P n := rfl

omit [NeZero ℓ] in
theorem nonneg_graph (P : Population ℓ) : 0 ≤ P.B :=
  mul_nonneg (mul_nonneg P.degree_pos.le (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (P.positive i).le (sq_nonneg _))

omit [NeZero ℓ] in
theorem hit_bounds
    (he : Path.Basis.Eligible P.η P.η B₁ 4 d (Path.fromTriple P.η P.triple))
    (hp : 0 < ‖profileVector P‖)
    (hm : ((x,g,u),z) ∈ hit P n B₁ B₂ d D c) :
    let H := trueOp P B₂ g u
    let X := graphX x z
    WeightOK H ∧ ‖(H^2) X‖ ≤ Path.momentCap D (min d (4/2)) ∧
    |P.ν * ⟪X,H X⟫ - score P| ≤ Path.signalFactor D (min d (4/2)) * (c*Path.scale n) := by
  let i := (⟨_,he⟩ : {i // Path.Basis.Eligible P.η P.η B₁ 4 d i})
  unfold hit Path.Basis.walkSuccess at hm
  simp only [Set.mem_ofPred_eq,Path.mixedEvent] at hm
  have hs := hm.symm i
  have ht := hm.trace i
  have hu := hm.moments i
  have hf := hm.openForm i
  simp only [i,Path.graphMatrices] at hs ht hu hf
  change (graphMat P B₂ g u).IsSymm at hs
  change (graphMat P B₂ g u ^ 2).trace = (n:ℝ) at ht
  have hs' := symm_operator hs
  refine ⟨⟨hs',(trace_operator_pow _ _).trans ht⟩,?_,?_⟩
  · let H := operator (graphMat P B₂ g u)
    have ha : 0 ≤ tr (H^4) := by
      obtain ⟨b,v,hv⟩ := diagonalize hs'
      exact (hv.pow 4).trace.symm ▸ sum_nonneg fun j _ => by positivity
    have hw : ‖H (graphX x z)‖ + ‖(H^2) (graphX x z)‖ +
        tr (H^4) / n ≤ Path.momentCap D (min d (4/2)) := by
      unfold H
      simp only [trace_operator_pow,norm_operator]
      have hh := norm_operator (graphMat P B₂ g u) (graphX x z) 1
      rw [pow_one,pow_one] at hh
      rw [hh,graphX_eq]
      exact hu
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (div_nonneg ha (Nat.cast_nonneg _))).trans hw)
  · rw [trueOp,form_operator,graphX_eq]
    unfold profileVector at hp
    rw [real_inner_self_eq_norm_sq,Path.profile_unit _ hp,one_pow,mul_one] at hf
    exact hf

def cutOp (P : Population ℓ) (B₂ s : ℝ) (g : Graph n) (u : Fin n → Fin ℓ) :=
  Probe.clip (s^2) 1 (trueOp P B₂ g u)

structure Ready (P : Population ℓ) (n : ℕ) (B₂ s A : ℝ) (v : Vertex n ℓ) : Prop where
  sym : Probe.Sym (cutOp P B₂ s v.1.2.1 v.1.2.2)
  op : ‖cutOp P B₂ s v.1.2.1 v.1.2.2‖ ≤ s⁻¹
  tr : Probe.tr (cutOp P B₂ s v.1.2.1 v.1.2.2 ^ 2) ≤ n
  form : A ≤ ⟪signed v.1.1 v.2,cutOp P B₂ s v.1.2.1 v.1.2.2 (signed v.1.1 v.2)⟫/n

omit [NeZero ℓ] in
theorem graphX_form (x : Draw n ℓ) (z : Loads n) (K : Op n) :
    ⟪graphX x z,K (graphX x z)⟫ = ⟪signed x z,K (signed x z)⟫/n := by
  rw [graphX,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    inv_pow,sq_sqrt (by positivity),div_eq_inv_mul]

omit [NeZero ℓ] in
theorem ready_of_hit (he : Path.Basis.Eligible P.η P.η B₁ 4 d (Path.fromTriple P.η P.triple))
    (hp : 0 < ‖profileVector P‖) (hs : 0 < s)
    (ha : Path.signalFactor D (min d (4/2)) * (c*Path.scale n) ≤
      score P - P.ν * (A + s^3 * (Path.momentCap D (min d (4/2)))^2))
    {v : Vertex n ℓ} (hv : v ∈ hit P n B₁ B₂ d D c) :
    Ready P n B₂ s A v := by
  obtain ⟨⟨x,g,u⟩,z⟩ := v
  obtain ⟨hw,hm,hf⟩ := hit_bounds he hp hv
  have hc := clip_bounds hw.symm (sq_pos_of_pos hs) zero_lt_one
  rw [sqrt_sq hs.le,div_one] at hc
  refine ⟨hc.symm,hc.op,hc.second.trans hw.trace.le,?_⟩
  rw [← graphX_form]
  have h₁ := (le_abs_self _).trans ((hc.form (graphX x z)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) (by positivity)))
  have h₂ := (neg_le_abs _).trans (hf.trans ha)
  change A ≤ ⟪graphX x z, Probe.clip (s^2) 1 (trueOp P B₂ g u) (graphX x z)⟫
  apply le_of_mul_le_mul_left _ P.strength
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ P.strength.le]

omit [NeZero ℓ] in
theorem clipping_level (hA : P.ν*A < score P) (M : ℝ) :
    ∃ s : ℝ, 0 < s ∧ P.ν * (A + s^3*M^2) < score P := by
  have h : Continuous (fun s : ℝ => P.ν * (A + s^3*M^2)) := by fun_prop
  have he := (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (gt_mem_nhds (show P.ν * (A+(0:ℝ)^3*M^2) < score P by simpa using hA))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  exact (hp.and he).exists

theorem good_weights (hB : P.B < 1) (hA : P.ν*A < score P) :
    ∃ B₂ s : ℝ, 0 < s ∧ ∀ᶠ n in atTop, IsProbabilityMeasure (Empirical.law P n) ∧
      ∃ E : Set (Vertex n ℓ), MeasurableSet E ∧
        1 - 95 / (n:ℝ) ≤ (Empirical.law P n).real E ∧ ∀ v ∈ E, Ready P n B₂ s A v := by
  obtain ⟨B₁,h₁,h₁'⟩ := exists_between hB
  obtain ⟨B₂,h₂,h₂'⟩ := exists_between h₁'
  obtain ⟨d,hd,he,hp⟩ := choice_true hB h₁.le
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  obtain ⟨D,c,_,_,h⟩ := lemma18_true (ℓ := ℓ) hδ ((hη.rate 0).trans (hη.rate_le 0))
    P.B B₁ B₂ (1-|P.τ|) 4 d (P.ν^2*P.Phi) 1 (nonneg_graph P) h₁ h₂ h₂'
    (sub_pos.mpr P.interaction) (by norm_num) hd zero_lt_one
  obtain ⟨s,hs,hgap⟩ := clipping_level hA (Path.momentCap D (min d (4/2)))
  have ht := (Path.scale_tendsto_zero.const_mul c).const_mul (Path.signalFactor D (min d (4/2)))
  rw [mul_zero,mul_zero] at ht
  refine ⟨B₂,s,hs,?_⟩
  filter_upwards [h,ht.eventually (ge_mem_nhds (sub_pos.mpr hgap))] with n hn ha
  obtain ⟨hpr,hm,hg⟩ := hn P hη (by linarith) le_rfl le_rfl
  rw [Real.rpow_neg (by positivity),Real.rpow_one,← div_eq_mul_inv] at hg
  exact ⟨hpr,_,hm,hg,fun _ hv => ready_of_hit he hp hs ha hv⟩

end GraphClustering.Recovery
end
