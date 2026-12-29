module

public import SpikeSpectral

/-! A measurable simultaneous success event under the independent joint law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


variable {B ν A T s₀ L η δ ε : ℝ}

abbrev Input (n : ℕ) := Op n × E n
abbrev Sample (n p : ℕ) := Input n × E p × Rect n p

def Controlled (B A T η : ℝ) (a : Input n) :=
  Probe.Sym a.1 ∧ ‖a.1‖ ≤ B ∧ ‖a.2‖^2 ≤ B*n ∧
    A-η ≤ ⟪a.2,a.1 a.2⟫/n ∧ tr (a.1^2)/n ≤ T+η

def event (B ν A T s₀ L η δ : ℝ) : Set (Sample n p) :=
  {v | Controlled B A T η v.1 ∧ |‖v.2.1‖^2/p-1| ≤ η ∧
    Success L δ ν s₀ v.1.1 v.1.2 v.2.1 v.2.2}

theorem controlled_measurable (n : ℕ) (B A T η : ℝ) :
    MeasurableSet {a : Input n | Controlled B A T η a} := by
  have h1 : Continuous (fun a : Input n => ‖a.1‖) := by fun_prop
  have h2 : Continuous (fun a : Input n => ‖a.2‖^2) := by fun_prop
  have h3 : Continuous (fun a : Input n => ⟪a.2,a.1 a.2⟫/n) := by fun_prop
  have h4 : Continuous (fun a : Input n => tr (a.1^2)/n) :=
    ((tr_continuous (I := Fin n)).comp (continuous_fst.pow 2)).div_const _
  exact ((sym_measurable n).preimage measurable_fst).inter
    ((measurableSet_le h1.measurable measurable_const).inter
    ((measurableSet_le h2.measurable measurable_const).inter
    ((measurableSet_le measurable_const h3.measurable).inter
      (measurableSet_le h4.measurable measurable_const))))

theorem event_measurable (n p : ℕ) (B ν A T L η δ : ℝ) (hs : 0 < s₀) :
    MeasurableSet (event (n := n) (p := p) B ν A T s₀ L η δ) := by
  let s := aspectRoot n p*s₀
  have hs' : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) hs.le
  have ht : Measurable (fun v : Sample n p => (positive v.1.1).edge s p + δ) :=
    (measurable_const.add (((tr_continuous (I := Fin n)).measurable.comp
      ((positive_measurable n).comp measurable_fst.fst)).div_const _)).add_const _
  have hrank : Continuous (fun z : E n × E p => rankOne ℝ z.1 z.2) := by
    have hr : Continuous (fun x : E n => (rankOne ℝ x : E p →L[ℝ] Rect n p)) :=
      (rankOne ℝ (E := E n) (F := E p)).continuous
    exact (hr.comp continuous_fst).clm_apply continuous_snd
  have hY : Continuous (fun v : Sample n p => observation ν v.1.2 v.2.1 v.2.2) := by
    have hp : Continuous (fun v : Sample n p => (v.1.2,v.2.1)) := by fun_prop
    have hz : Continuous (fun v : Sample n p => v.2.2) := by fun_prop
    have hsc : Continuous (fun _ : Sample n p => √(ν/√((n:ℝ)*p))) := continuous_const
    have hr := hrank.comp hp
    have he := hz.add (hsc.smul hr)
    exact he
  have hJ : Measurable (fun v : Sample n p => (positive v.1.1).J s) :=
    (root_measurable n hs').comp measurable_fst.fst
  let F := fun v : Sample n p => objective s₀ v.1.1 (observation ν v.1.2 v.2.1 v.2.2)
  have hF : Measurable F :=
    (measurable_const (a := (√(n:ℝ))⁻¹)).smul (mcomp hJ hY.measurable)
  have hq : Measurable (fun v : Sample n p => unit v.2.1) := by
    unfold unit
    fun_prop
  have hx := mapply hF hq
  have hW := hF.sub (hrank.measurable.comp (hx.prodMk hq))
  have hw : Continuous (fun v : Sample n p => |‖v.2.1‖^2/p-1|) := by fun_prop
  exact ((controlled_measurable n B A T η).preimage measurable_fst).inter
    ((measurableSet_le hw.measurable measurable_const).inter
      ((measurableSet_lt ht (hF.norm.pow_const 2)).inter
        ((measurableSet_le (hW.norm.pow_const 2) (ht.sub_const (δ/2))).inter
          (measurableSet_le hx.norm measurable_const))))

theorem gaussian_column_norm (hB : 1 ≤ B) (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (n:ℝ) ≤ B*p → (p:ℝ) ≤ B*n →
      (stdGaussian (E p)).real {w | ¬ |‖w‖^2/p-1| ≤ η} ≤ ε := by
  have hb := zero_lt_one.trans_le hB
  filter_upwards [gaussian_norm_tail hB (div_pos hη hb),budget he,eventually_gt_atTop 0]
    with n hn hbudget hn' p hlow hhigh
  have hp : 0 < (p:ℝ) := pos_of_mul_pos_right
    (lt_of_lt_of_le (by exact_mod_cast hn' : 0 < (n:ℝ)) hlow) hb.le
  refine le_trans (measureReal_mono ?_) ((hn p hhigh).trans hbudget.1)
  intro w hw
  have hg : η < |‖w‖^2/p-1| := lt_of_not_ge hw
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,lt_div_iff₀ hp] at hg
  refine lt_of_le_of_lt ?_ hg
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left hlow hη.le]

theorem event_bound (h : Choice B ν A T s₀ L η) (hd : Small L δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (n:ℝ) ≤ B*p → (p:ℝ) ≤ B*n →
    ∀ (μ : Measure (Input n)) [IsProbabilityMeasure μ],
      (μ.prod ((stdGaussian (E p)).prod (iid n p))).real (event B ν A T s₀ L η δ)ᶜ ≤
        μ.real {a | ¬ Controlled B A T η a} + (ε+ε) := by
  filter_upwards [success_uniform h hd he,gaussian_column_norm h.large h.eta he,eventually_gt_atTop 0]
    with n hn hw hn' p hlow hhigh μ hμ
  have hm := (event_measurable n p B ν A T L η δ h.s₀pos).compl
  refine prob_sections hm le_rfl (add_nonneg he.le he.le) ?_
  intro a ha
  have hvalid : Controlled B A T η a := not_not.mp ha
  have hm' := hm.preimage (measurable_const (a := a) |>.prodMk measurable_id)
  refine prob_sections hm' (hw p hlow hhigh) he.le ?_
  intro w hw'
  have hnorm : |‖w‖^2/p-1| ≤ η := not_not.mp hw'
  obtain ⟨hK,hop,hx,hf,ht⟩ := hvalid
  have g : Data B A T η a.1 a.2 w := ⟨hn',hlow,hhigh,hK,hop,hx,hf,ht,hnorm⟩
  refine le_trans (measureReal_mono ?_) (hn p a.1 a.2 w g)
  intro Z hZ hgood
  exact hZ ⟨⟨hK,hop,hx,hf,ht⟩,hnorm,hgood⟩

theorem event_overlap (h : Choice B ν A T s₀ L η) (hd : Small L δ)
    (hn : 0 < n) (hlow : (n:ℝ) ≤ B*p) (hhigh : (p:ℝ) ≤ B*n)
    {K : Op n} {x : E n} {w : E p} {Z : Rect n p}
    (hv : ((K,x),w,Z) ∈ event B ν A T s₀ L η δ) {u : E p}
    (hu : ‖u‖ = 1)
    (htop : ‖objective s₀ K (observation ν x w Z) u‖ =
      ‖objective s₀ K (observation ν x w Z)‖) :
    cosine L δ * ‖w‖ ≤ |⟪u,w⟫| := by
  obtain ⟨⟨hK,hop,hx,hf,ht⟩,hnorm,he⟩ := hv
  exact all_maximizers h hd ⟨hn,hlow,hhigh,hK,hop,hx,hf,ht,hnorm⟩ he hu htop

end GraphClustering.Spike
end
