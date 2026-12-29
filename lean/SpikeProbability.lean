module

public import SpikeCross
public import SpikeNoise

/-! Uniform probability bounds for a deterministic spectrum, column shift and direction. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


variable {L s t δ ε : ℝ} {q : E p} {d : Spectrum n} {a : E n} {X : Rect n p}

def RowsOK (d : Spectrum n) (s t δ : ℝ) (a : E n) (X : Rect n p) :=
  ‖X‖^2 ≤ t-δ/2 ∧ DiagOK d s t δ X ∧ CrossOK d s t δ a X

theorem budget (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1/(n:ℝ)^4 ≤ ε ∧ (n:ℝ)*(1/(n:ℝ)^4) ≤ ε ∧ (n:ℝ)^2*(1/(n:ℝ)^4) ≤ ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/ε)),
    eventually_ge_atTop 1] with n hn hp
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have h0 : 0 < (n:ℝ) := by positivity
  have hh : 1/(n:ℝ) ≤ ε := by
    rw [div_le_iff₀ h0,mul_comm]
    exact (div_le_iff₀ he).mp hn
  have hh' : (n:ℝ)^2*(1/(n:ℝ)^4) ≤ ε := by
    refine le_trans ?_ hh
    field_simp
    exact h1
  have h2 : (n:ℝ)*(1/(n:ℝ)^4) ≤ ε :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2) (by positivity)) hh'
  exact ⟨(le_mul_of_one_le_left (by positivity) h1).trans h2,h2,hh'⟩

theorem projected_bound (hL : 1 ≤ L) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (d : Spectrum n) (s : ℝ) (a : E n),
    Bounds L p d s a → ∀ (q : E p), ‖q‖ = 1 →
    (iid n p).real {G | d.edge s p+δ-δ/2 < ‖d.projected s q G‖^2} ≤ ε := by
  have hmin : 0 < min (δ/2) ε := lt_min (half_pos hd) he
  filter_upwards [weighted_noise_tail hL hmin] with n hh p d s a h q hq
  have h' : (iid n p).real {G | d.edge s p + min (δ/2) ε < ‖d.weighted s G‖^2} ≤ min (δ/2) ε :=
    hh p h.ppos h.aspect d.b s d.C (d.J s) d.c h.spos h.smin d.nonneg h.weight d.diag_C (d.diag_J s)
  refine le_trans (measureReal_mono ?_) (h'.trans (min_le_right ..))
  intro G hG
  have hx : d.edge s p+δ-δ/2 < ‖d.projected s q G‖^2 := hG
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (norm_nonneg _) (d.projected_norm s q G hq) 2)
  linarith only [hx,min_le_left (δ/2) ε]

theorem rows_bound (hL : 1 ≤ L) (hd : Small L δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (d : Spectrum n) (s : ℝ) (a : E n),
    Bounds L p d s a → ∀ (q : E p), ‖q‖ = 1 →
    (iid n p).real {G | ¬ RowsOK d s (d.edge s p + δ) δ a (d.projected s q G)} ≤ 4*ε := by
  have hl := zero_lt_one.trans_le hL
  have hr := half_pos hd.pos
  obtain ⟨u,hu,hcost⟩ := signs_small L δ he
  have hk : 0 < δ/(2*L) := div_pos hd.pos (by positivity)
  filter_upwards [projected_bound hL hd.pos he,quad_risk hL hr hk,
    lin_risk hL hr (mul_pos hr hu),erase_small hL hd.pos (δ/2),budget he]
    with n hn hqk hlk hsize hbudget p d s a h q hq
  have hdiag := (h.diag_prob hq hr hd.pos (h.edge_add hd.le_one) hsize hqk).trans hbudget.2.1
  have hcross := (h.cross_prob hq hr hd.pos hu (h.edge_add hd.le_one) hlk).trans
    (add_le_add hbudget.2.2 hcost)
  refine le_trans (prob_union ?_ (hn p d s a h q hq)
    ((measureReal_union_le _ _).trans (add_le_add hdiag hcross))) (by linarith)
  intro G hG
  by_cases hx : ‖d.projected s q G‖^2 ≤ d.edge s p + δ - δ/2
  · by_cases ha : DiagOK d s (d.edge s p+δ) δ (d.projected s q G)
    · exact Or.inr (Or.inr ⟨hx,fun hc => hG ⟨hx,ha,hc⟩⟩)
    · exact Or.inr (Or.inl ⟨hx,ha⟩)
  · exact Or.inl (lt_of_not_ge hx)

theorem column_bound (hL : 1 ≤ L) (hd : Small L δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (d : Spectrum n) (s : ℝ) (a : E n),
    Bounds L p d s a → ∀ (q : E p), ‖q‖ = 1 →
    ∀ (X : Rect n p), X q = 0 → RowsOK d s (d.edge s p+δ) δ a X →
      (stdGaussian (E n)).real {g | ¬ Margin L (d.edge s p+δ) δ q
        (X + rankOne ℝ (d.column s (g+a)) q)} ≤ 2*ε := by
  let D := max L (L*((δ/2)⁻¹*L))
  have hD : L ≤ D := le_max_left ..
  have h1 := hL.trans hD
  filter_upwards [gaussian_shifted_tail h1 hd.pos,gaussian_norm_tail h1 zero_lt_one,budget he]
    with n hshift hnorm hbudget p d s a h q hq X hXq hx
  have hp : (n:ℝ) ≤ D*n := le_mul_of_one_le_left (by positivity) h1
  have hr := half_pos hd.pos
  let R := left X (d.edge s p+δ)
  have hR : ‖R‖ ≤ (δ/2)⁻¹ := left_norm hr hx.1
  have hT : ‖d.sandwich s R‖ ≤ D := by
    refine (d.sandwich_norm s R).trans (le_trans ?_ (le_max_right ..))
    have hl := h.pos
    have hi := h.J_le
    gcongr
  have hbad := (hshift n hp _ a (d.sandwich_sym s (left_sym hr hx.1)) hT
    (h.shift.trans (mul_le_mul_of_nonneg_right hD (by positivity)))).trans hbudget.1
  have hnorm' := (hnorm n hp).trans hbudget.1
  rw [two_mul]
  refine prob_union ?_ hbad hnorm'
  intro g hg
  by_cases hcol : ColumnOK d s (d.edge s p+δ) δ a X g
  · right
    have hng : ¬ ‖g‖^2 ≤ 2*n := fun hgn =>
      hg (h.margin hq hXq hd rfl hx.1 hx.2.1 hx.2.2 hcol hgn)
    change 1*(n:ℝ) < |‖g‖^2 - n|
    exact lt_of_lt_of_le (by linarith) (le_abs_self (‖g‖^2-(n:ℝ)))
  · exact Or.inl (lt_of_not_ge hcol)

theorem margin_measurable (L t δ : ℝ) (q : E p) :
    MeasurableSet {Y : Rect n p | Margin L t δ q Y} := by
  have h1 : Continuous (fun Y : Rect n p => ‖Y‖^2) := by fun_prop
  have h2 : Continuous (fun Y : Rect n p => ‖Y - rankOne ℝ (Y q) q‖^2) := by fun_prop
  have h3 : Continuous (fun Y : Rect n p => ‖Y q‖) := by fun_prop
  exact (measurableSet_lt measurable_const h1.measurable).inter
    ((measurableSet_le h2.measurable measurable_const).inter
      (measurableSet_le h3.measurable measurable_const))

def exposed (d : Spectrum n) (s : ℝ) (a : E n) (q : E p) (v : Rect n p × E n) :=
  d.projected s q v.1 + rankOne ℝ (d.column s (v.2+a)) q

theorem exposed_measurable (d : Spectrum n) (s L t δ : ℝ) (a : E n) (q : E p) :
    MeasurableSet {v | ¬ Margin L t δ q (exposed d s a q v)} := by
  have hF : Continuous (exposed d s a q) := by
    unfold exposed Spectrum.column
    exact ((d.projected_cont s q).comp continuous_fst).add (by fun_prop)
  exact ((margin_measurable L t δ q).preimage hF.measurable).compl

theorem exposed_margin (d : Spectrum n) (s L t δ : ℝ) (a : E n) (hq : ‖q‖ = 1) :
    (iid n p).real {G | ¬ Margin L t δ q (d.weighted s (G + rankOne ℝ a q))} =
      ((iid n p).prod (stdGaussian (E n))).real
        {v | ¬ Margin L t δ q (exposed d s a q v)} := by
  have hi (G : Rect n p) (x : E n) :
      (¬ Margin L t δ q (exposed d s a q (G,x))) ↔
        (¬ Margin L t δ q (exposed d s a q (G-rankOne ℝ (G q) q,x))) := by
    simp only [exposed,d.projected_erase s q hq]
  rw [← expose_column hq (exposed_measurable d s L t δ a q) hi]
  simp only [exposed,d.shifted_decomp s a hq,Set.mem_ofPred_eq]

/-- Uniform success for deterministic parameters, simultaneously for all
near maximizers of the weighted feature objective. -/
theorem uniform_margin (hL : 1 ≤ L) (hd : Small L δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (d : Spectrum n) (s : ℝ) (a : E n),
    Bounds L p d s a → ∀ (q : E p), ‖q‖ = 1 →
    (iid n p).real {G | ¬ Margin L (d.edge s p+δ) δ q
      (d.weighted s (G + rankOne ℝ a q))} ≤ ε := by
  have hp : 0 < ε/6 := by positivity
  filter_upwards [rows_bound hL hd hp,column_bound hL hd hp] with n hn hcol p d s a h q hq
  rw [exposed_margin d s L _ δ a hq]
  refine (prob_sections (ν := stdGaussian (E n))
    (exposed_measurable d s L (d.edge s p+δ) δ a q) (hn p d s a h q hq)
    (show 0 ≤ 2*(ε/6) by positivity) ?_).trans (by linarith)
  intro G hG
  exact hcol p d s a h q hq (d.projected s q G) (d.projected_kill s q hq G) (not_not.mp hG)

end GraphClustering.Spike
end
