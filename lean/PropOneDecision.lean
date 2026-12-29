module

public import PropOneControl
public import PropOneSplit
public import PropOneSigns
public import PropOneNullExpectation

/-! Conditional success of direction estimation and prediction from the split observation. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood GraphClustering.Replicate GraphClustering.Reference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {P : Population ℓ}
variable {x : Draw n ℓ} {z : Loads n} {w : E p} {g : Graph n} {u : Fin n → Fin ℓ}
variable {δ R b α C A B B₁ B₂ η D c s ν Λ d ε : ℝ}
variable {t a r : ℝ} {v : Vertex n ℓ} {K : Op n}


def align (K : Op n) (t : ℝ) (Y : Angular.Data n p) : E p :=
  Spike.direction (√((p:ℝ)/n)*t) K (matrix Y)

theorem align_meas (K : Op n) (t : ℝ) : Measurable (align (p := p) K t) :=
  (Spike.direction_measurable _ K).comp matrix_continuous.measurable

def classify (K : Op n) (t : ℝ) (Y : Pair n p) : Spins n :=
  predict Y.2 (align K t Y.1)

theorem classify_meas (K : Op n) (t : ℝ) : Measurable (classify (p := p) K t) :=
  (measurable_predict (n := n) (p := p)).comp
    (f := fun z : Pair n p => (z.2,align K t z.1))
    (measurable_snd.prodMk ((align_meas (p := p) K t).comp measurable_fst))

def decideSigns (P : Population ℓ) (B₂ s t α : ℝ) (g : Graph n × (Fin n → Fin ℓ))
    (Y : Pair n p) : Spins n :=
  classify (cutOp P B₂ s g.1 g.2) t (splitNoise (√α) (√(1-α)) Y)

theorem decide_meas (P : Population ℓ) (B₂ s t α : ℝ) (g : Graph n × (Fin n → Fin ℓ)) :
    Measurable (decideSigns (p := p) P B₂ s t α g) :=
  (classify_meas (p := p) (cutOp P B₂ s g.1 g.2) t).comp (split_meas (√α) (√(1-α)))

def shifted (ν : ℝ) (v : Vertex n ℓ) (w : E p) (e : Angular.Data n p) :=
  feature ν (signed v.1.1 v.2) w + e

def badPair (P : Population ℓ) (K : Op n) (t α a : ℝ) (v : Vertex n ℓ) (w : E p) :=
  {e : Pair n p | overlap (marks v.1.1)
    (classify K t (shifted (α*P.ν) v w e.1,shifted ((1-α)*P.ν) v w e.2)) < a}

theorem badPair_meas (P : Population ℓ) (K : Op n) (t α a : ℝ) (v : Vertex n ℓ) (w : E p) :
    MeasurableSet (badPair P K t α a v w) := by
  have h : Measurable (fun e : Pair n p =>
      (shifted (α*P.ν) v w e.1,shifted ((1-α)*P.ν) v w e.2)) :=
    (measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd)
  exact measurableSet_lt ((measurable_of_countable (overlap (marks v.1.1))).comp
    ((classify_meas (p := p) K t).comp h)) measurable_const

def aligned (ν : ℝ) (K : Op n) (t c : ℝ) (v : Vertex n ℓ) (w : E p) :=
  {e : Angular.Data n p | c*‖w‖ ≤ |⟪align K t (shifted ν v w e),w⟫|}

theorem aligned_meas (ν : ℝ) (K : Op n) (t c : ℝ) (v : Vertex n ℓ) (w : E p) :
    MeasurableSet (aligned ν K t c v w) := by
  have h : Measurable (shifted ν v w) := measurable_const.add measurable_id
  have ht := (align_meas K t).comp h
  exact measurableSet_le measurable_const (((show Continuous (fun u : E p => |⟪u,w⟫|) by fun_prop).measurable).comp ht)

theorem align_probability (hν : 0 < ν) (hn : 0 < n) (hp : 0 < p)
    (K : Op n) (t c : ℝ) (v : Vertex n ℓ) (w : E p) :
    (stdGaussian (Angular.Data n p)).real (aligned ν K t c v w)ᶜ =
      (noise (Fin n) (Fin p)).real {Z | |⟪Spike.direction (√((p:ℝ)/n)*t) K
        (Z + √(ν/√((n:ℝ)*p)) • InnerProductSpace.rankOne ℝ (signed v.1.1 v.2) w),w⟫| < c*‖w‖} := by
  let M := √(ν/√((n:ℝ)*p)) • InnerProductSpace.rankOne ℝ (signed v.1.1 v.2) w
  have hm : MeasurePreserving matrix (stdGaussian (Angular.Data n p))
      (noise (Fin n) (Fin p)) := ⟨matrix_continuous.measurable,rfl⟩
  have hd : Measurable (fun Z : Rect n p => Spike.direction (√((p:ℝ)/n)*t) K (Z + M)) :=
    (Spike.direction_measurable _ K).comp (measurable_id.add measurable_const)
  have hs := measurableSet_lt ((show Continuous (fun u : E p => |⟪u,w⟫|) by fun_prop).measurable.comp hd) (measurable_const (a := c*‖w‖))
  refine Eq.trans ?_ (hm.measureReal_preimage hs.nullMeasurableSet)
  congr 1
  ext e
  simp only [aligned,Set.mem_compl_iff,Set.mem_ofPred_eq,not_le,align,shifted,matrix_add,
    feature_operator hν hn hp,Set.mem_preimage]
  rw [add_comm]

theorem classify_error (P : Population ℓ) (hα : α < 1) (hb : 1 ≤ b) (hc : 0 < c) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ {n p : ℕ}, Side n p b → ∀ (K : Op n) (t : ℝ) (v : Vertex n ℓ) (w : E p) (η : ℝ),
        Many v.2 → centered η w →
        (twoNoise n p).real (badPair P K t α a v w) ≤
          (stdGaussian (Angular.Data n p)).real (aligned (α*P.ν) K t c v w)ᶜ + C/n := by
  have hb' := zero_lt_one.trans_le hb
  have hν := mul_pos (sub_pos.mpr hα) P.strength
  obtain ⟨a,C,ha,hC,h⟩ := predict_tail
    (show 0 < √(((1-α)*P.ν) * c^2 / (2*b)) by positivity)
  refine ⟨a,C,ha,hC,?_⟩
  intro n p hs K t v w η hm hw
  refine by_sections (badPair_meas P K t α a v w) (aligned_meas (α*P.ν) K t c v w)
    (by positivity) ?_
  intro e he
  let u := align K t (shifted (α*P.ν) v w e)
  have hu : ‖u‖ = 1 := Spike.direction_unit _ _ _ hs.hp
  have hproj := strong_projection hν hb hs hw hc (v := u) he
  exact h v.1.1 v.2 hm.1 hm.2 w u _ hu hν hproj

theorem conditional_error (P : Population ℓ) (hα : 0 < α) (hα' : α < 1)
    (hA : 0 < A) (hb : 1 ≤ b) (s B₂ : ℝ)
    (ht : 1 / ((α*P.ν)*A) < t) (ht' : t < 1/√(1:ℝ)) :
    ∃ a C η : ℝ, 0 < a ∧ 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ p, Side n p b → ∀ (v : Vertex n ℓ) (w : E p),
      Ready P n B₂ s A v → Many v.2 → centered η w →
      (twoNoise n p).real (badPair P (cutOp P B₂ s v.1.2.1 v.1.2.2) t α a v w) ≤ ε + C/n := by
  let L := max b (max 2 s⁻¹)
  have hL : b ≤ L := le_max_left _ _
  have h₂ : 2 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hν := mul_pos hα P.strength
  obtain ⟨c,η,hc,hη,h⟩ := Spike.direction_uniform (hb.trans hL) hν hA zero_lt_one ht ht'
  obtain ⟨a,C,ha,hC,hr⟩ := classify_error P hα' hb hc
  refine ⟨a,C,η,ha,hC,hη,?_⟩
  intro ε hε
  filter_upwards [h ε hε] with n hn p hp v w hv hm hw
  refine (hr hp _ t v w η hm hw).trans (add_le_add_left ?_ _)
  rw [align_probability hν hp.hn hp.hp]
  refine hn p (hp.aspect.trans (by gcongr)) (hp.reverse.trans (by gcongr)) _ _ _ hv.sym
    (hv.op.trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((signed_size _ hm).trans (by gcongr)) ((sub_le_self _ hη.le).trans hv.form)
    ?_ (le_trans hw (min_le_left _ _))
  exact (div_le_one_of_le₀ hv.tr (by positivity)).trans (le_add_of_nonneg_right hη.le)

end GraphClustering.Recovery
end
