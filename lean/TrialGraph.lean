module

public import TrialGraphReady
public import GraphRandomRule

/-! A common event with inverse-cubic failure probability, using the actual
fair-bit law for color sampling and the fitted posterior for auxiliary labels. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Classical Topology
namespace GraphClustering.TrialSearch

open Degree LocalLaw CandidateNet Inference PairTest GraphInputs

variable {ℓ n p k : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ} {ξ : Param ℓ}
    {B₁ B₂ C D c l b Λ K r σ : ℝ} {e : Triple ℓ} {i : Index ℓ n}

open GraphRetain

private theorem walk_good (S : Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1) (Λ : ℝ) :
    ∃ C D c W : ℝ, 0 < W ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l → l ≤ Λ →
      let law := Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)
      IsProbabilityMeasure law ∧
      MeasurableSet (Good (n := n) F B₁ B₂ D c C P) ∧
      1 - W / (n:ℝ)^3 ≤ law.real (Good F B₁ B₂ D c C P) := by
  have hbox : {η : Param ℓ | InBox F.δ F.R η}.Nonempty :=
    F.nonempty.mono fun _ hη => F.box _ hη
  obtain ⟨A,_,_,hfit⟩ := UniformFit.fit_joint F.positive (limits F).1 hbox
  obtain ⟨hl,hu⟩ := cut_between hB
  obtain ⟨C,D,c,hC,_,_,hmain⟩ := hfit F.limit (cut B₁ B₂) B₂ (1-F.strong) 4
    (floorNorm F) Λ 3 (limits F).2.2.le (S.lower.trans hl) hu hB' (sub_pos.mpr F.strong_lt)
      (by norm_num) (floorNorm_pos F) (by norm_num)
  refine ⟨C,D,c,2*C + A * √95,by positivity,?_⟩
  filter_upwards [hmain] with n hn
  intro P l hP hl
  have hp := original F hP
  have hh := hn P (F.box _ hP.1) (by linarith [hp.strong]) hp.level (hP.2.2.trans_le hl)
  have he : (n:ℝ)^(-(3:ℝ)) = ((n:ℝ)^3)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  rw [he] at hh
  rw [div_eq_mul_inv]
  exact hh

private theorem radius_cost (hb : 1 ≤ b) :
    ∀ᶠ n : ℕ in atTop, MatrixInputs.cost 1 b n ≤ ENNReal.ofReal (8 / (n:ℝ)^3) := by
  have hb' : 0 < b := by linarith
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul_left
    ((12*b)^2*16*3)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually h] with n hn h'
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by have := log_natCast_nonneg n; positivity),
    Real.norm_of_nonneg (by positivity), one_mul] at h'
  have he : MatrixInputs.threshold b n = (n:ℝ) ^ (1/6:ℝ) / (12*b) := by
    rw [MatrixInputs.threshold, Path.scale, Real.sqrt_eq_rpow,
      ← Real.rpow_add hp, show (1/2:ℝ) + -(1/3) = 1/6 by norm_num]
  have hq : -(MatrixInputs.threshold b n)^2 / 16 ≤ -log ((n:ℝ)^3) := by
    rw [he,div_pow,← Real.rpow_mul_natCast hp.le,show (1/6:ℝ)*(↑(2:ℕ)) = 1/3 by norm_num,
      Real.log_pow]
    push_cast
    field_simp
    linarith
  have hx := Real.exp_le_exp.mpr hq
  rw [Real.exp_neg,Real.exp_log (by positivity)] at hx
  rw [MatrixInputs.cost,Nat.cast_one,one_mul,Probe.ex,div_eq_mul_inv (8:ℝ),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  norm_num
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hx) 8

private theorem color_reliable (F : Classes ℓ) (h₀ : 0 < B₂) (h₁ : B₂ < 1) :
    ∃ k j : ℕ, ∀ᶠ n : ℕ in atTop,
    Path.Color.BitProgram n (Path.Basis.walkCutoff n B₂) k j ∧
    ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l →
      IsProbabilityMeasure (Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)) →
      ∃ V : Set (Vertex n ℓ), MeasurableSet V ∧
      Path.Basis.walkLaw P (CandidateNet.fit F) Vᶜ ≤ ENNReal.ofReal (1 / (n:ℝ)^3) ∧
      ∀ v ∈ V, GraphRandom.one n B₂ k
        {z | GraphApprox.Accurate F B₂ v (Path.Color.bitDraws z)}ᶜ ≤ ENNReal.ofReal (1 / (n:ℝ)^3) := by
  obtain ⟨d,k,j,h⟩ := Path.Color.polynomial_bit_approximation
    (half_pos F.positive) (F.R+1) h₀ h₁ 3
  refine ⟨k,j,?_⟩
  filter_upwards [h, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*(F.R+1)^2/(F.δ/2)))] with n hh hn hsize
  let L := Path.Basis.walkCutoff n B₂
  obtain ⟨ha,hb,hprogram⟩ := hh L (Path.Basis.walkCutoff_spec n h₀ h₁).2.2
  have he : (n:ℝ)^(-(3:ℝ)) = 1 / (n:ℝ)^3 := by
    rw [Real.rpow_neg (by positivity), one_div]
    norm_cast
  rw [he] at ha hb
  refine ⟨hprogram,?_⟩
  intro P l hP hprob
  let G := GraphRandom.refused (n := n) L ((F.R+1)^2/(F.δ/2)) ((n : ℝ)^d)
  let W := Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)
  let V := {v : Vertex n ℓ | v.1.2.1 ∈ G}
  have hmeas : MeasurableSet V := (Set.toFinite G).measurableSet.preimage
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hbox := NetFit.enlarge F.positive (F.box _ hP.1)
  have hτ : |P.τ| ≤ 1 := hP.2.1.2.trans ((F.stop _ hP.1).trans F.strong_lt.le)
  refine ⟨Vᶜ,hmeas.compl,?_,?_⟩
  · rw [compl_compl,ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
    change W.real V ≤ _
    rw [Path.Basis.walkLaw_graph (half_pos F.positive) hbox
      (CandidateNet.fit_box F hn) hsize G,GraphRandom.refused_avg]
    exact ha ℓ P.η P.τ hbox hτ
  intro v hv
  have hg : v.1.2.1 ∉ G := hv
  have hg' := not_or.mp hg
  have hp := hb _ (not_not.mp hg'.1) hg'.2 ℓ _ (CandidateNet.fit_box F hn v.1.2.1) v.1.2.2
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), ← measureReal_def,
    GraphRandom.one, GraphRandom.fair_avg]
  simpa only [GraphApprox.Accurate,Path.Approx.Accurate,Set.mem_compl_iff,Set.mem_ofPred_eq,
    not_forall,exists_prop,not_le] using hp

variable {W : ℝ}

/-- The Gaussian radius, simultaneous path bounds, and all bit-generated color
approximations are valid on a common event. -/
private theorem common_event (hW : 0 < W) (hb : 1 ≤ b) (hs : Probe.Side n p b)
    (hr : MatrixInputs.cost 1 b n ≤ ENNReal.ofReal (8 / (n:ℝ)^3))
    [hprob : IsProbabilityMeasure (Path.Basis.walkLaw (n := n) P (CandidateNet.fit F))]
    (hG : MeasurableSet (Good (n := n) F B₁ B₂ D c C P))
    (hg : 1 - W / (n:ℝ)^3 ≤
      (Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)).real (Good F B₁ B₂ D c C P))
    {V : Set (Vertex n ℓ)} (hV : MeasurableSet V)
    (hv : Path.Basis.walkLaw P (CandidateNet.fit F) Vᶜ ≤ ENNReal.ofReal (1 / (n:ℝ)^3))
    (hcolor : ∀ v ∈ V, GraphRandom.one n B₂ k
      {z | GraphApprox.Accurate F B₂ v (Path.Color.bitDraws z)}ᶜ ≤ ENNReal.ofReal (1 / (n:ℝ)^3)) :
    ∃ G : Set (Base ℓ n p k B₂), MeasurableSet G ∧
      baseLaw F P n p k B₂ Gᶜ ≤ ENNReal.ofReal ((8+(W+1)+1)/(n:ℝ)^3) ∧
      ∀ d ∈ G, Common F B₁ B₂ D c C b P d := by
  let U := (Good (n := n) F B₁ B₂ D c C P ∩ bounded n ℓ) ∩ V
  let E := radius p n b ×ˢ U
  have hE : MeasurableSet E := (radius_measurable p n b).prod
    ((hG.inter (bounded_measurable n ℓ)).inter hV)
  have hu : Path.Basis.walkLaw P (CandidateNet.fit F) Uᶜ ≤
      ENNReal.ofReal (W/(n:ℝ)^3) + ENNReal.ofReal (1/(n:ℝ)^3) := by
    unfold U
    rw [Set.compl_inter]
    exact (measure_union_le _ _).trans (add_le_add (walk_retain hG hg) hv)
  have he : GraphSample.fitted F P n p Eᶜ ≤ ENNReal.ofReal (8/(n:ℝ)^3) +
      (ENNReal.ofReal (W/(n:ℝ)^3) + ENNReal.ofReal (1/(n:ℝ)^3)) :=
    prod_retain ((radius_bound hb hs).trans hr) hu
  let A := {d : Base ℓ n p k B₂ | GraphApprox.Accurate F B₂ d.1.2 (Path.Color.bitDraws d.2)}
  have hA : MeasurableSet A := by
    let T := {x : (Graph n × (Fin n → Fin ℓ)) × GraphRandom.Code n B₂ k |
      Path.Approx.Accurate (Path.fromGraph (CandidateNet.fit F x.1.1) x.1.1 x.1.2)
        (Path.Color.bitDraws x.2)}
    have hf : Measurable (fun d : Base ℓ n p k B₂ => (d.1.2.1.2,d.2)) :=
      measurable_fst.snd.fst.snd.prodMk measurable_snd
    have ht := (Set.toFinite T).measurableSet.preimage hf
    simp only [T, Set.preimage_ofPred_eq] at ht
    unfold A GraphApprox.Accurate
    exact ht
  let G := (E ×ˢ Set.univ) ∩ A
  have hm : MeasurableSet G := (hE.prod MeasurableSet.univ).inter hA
  have : IsProbabilityMeasure (GraphSample.fitted F P n p) := by
    unfold GraphSample.fitted
    infer_instance
  refine ⟨G,hm,?_,fun _ hd => ⟨hd.1.1.1,hd.1.1.2.1,hd.2⟩⟩
  rw [baseLaw, Measure.prod_apply hm.compl, add_div, add_div, add_div,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine GraphRandom.integral_good _ _ hE he ?_ (fun _ => prob_le_one)
  intro x hx
  refine (measure_mono ?_).trans (hcolor x.2 hx.2.2)
  intro z hz h
  exact hz ⟨⟨hx,Set.mem_univ z⟩,h⟩

/-- The constants are fixed before the dimensions and population. The very
same path computation supplies every candidate at every attenuation level. -/
theorem graph_ready (S : Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    ∃ k j : ℕ, ∃ B K : ℝ, 2 ≤ B ∧ 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
    Path.Color.BitProgram n (Path.Basis.walkCutoff n B₂) k j ∧
    ∀ p, Probe.Side n p b → ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l → 1 ≤ l → l ≤ Λ →
    IsProbabilityMeasure (Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)) ∧
    ∃ G : Set (Base ℓ n p k B₂), MeasurableSet G ∧
      baseLaw F P n p k B₂ Gᶜ ≤ ENNReal.ofReal (K/(n:ℝ)^3) ∧
      ∀ d ∈ G, Ready F B₁ B₂ Λ P l B K d := by
  obtain ⟨C,D,c,W,hW,hw⟩ := walk_good S hB hB' Λ
  obtain ⟨k,j,hk⟩ := color_reliable F (((limits F).2.2.trans S.lower).trans hB) hB'
  obtain ⟨B,K,h₁,h₂,h₃,hready⟩ := ready_of_common S hB hB' hb hΛ C D c (8+(W+1)+1)
  refine ⟨k,j,B,K,h₁,h₂,?_⟩
  filter_upwards [hw,hk,hready,radius_cost hb] with n hw' hk' hr hh
  refine ⟨hk'.1,?_⟩
  intro p hs P l hP hl hl'
  obtain ⟨hprob,hg,hgg⟩ := hw' P l hP hl'
  obtain ⟨V,hV,hv,ha⟩ := hk'.2 P l hP hprob
  obtain ⟨G,hG,hcost,hu⟩ := common_event hW hb hs hh hg hgg hV hv ha
  exact ⟨hprob,G,hG,hcost.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right h₃ (by positivity))),
    fun d hd => hr p hs P l hP hl k d (hu d hd)⟩

end GraphClustering.TrialSearch
end
