module

public import PropOneWeights
public import PropOneLoads
public import SpikeRecovery
public import SpikeGaussian

/-! Product bounds and deterministic margins for the two independent feature matrices. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {P : Population ℓ}
variable {x : Draw n ℓ} {z : Loads n} {w : E p} {g : Graph n} {u : Fin n → Fin ℓ}
variable {δ R b α C A B B₁ B₂ η D c s ν Λ d ε : ℝ}


theorem by_sections {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ρ : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {S : Set (X × Y)} {U : Set X} (hS : MeasurableSet S) (hU : MeasurableSet U) (he : 0 ≤ ε)
    (hf : ∀ x ∈ U, ρ.real {y | (x,y) ∈ S} ≤ ε) :
    (μ.prod ρ).real S ≤ μ.real Uᶜ + ε := by
  let R := S ∩ (U ×ˢ (Set.univ : Set Y))
  have h : S ⊆ Uᶜ ×ˢ Set.univ ∪ R := by
    rintro ⟨x,y⟩ h
    by_cases hx : x ∈ U
    · exact Or.inr ⟨h,hx,Set.mem_univ _⟩
    · exact Or.inl ⟨hx,Set.mem_univ _⟩
  refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod,probReal_univ,mul_one]
  apply add_le_add_right
  · apply (ENNReal.ofReal_le_ofReal_iff he).mp
    rw [ofReal_measureReal,Measure.prod_apply (hS.inter (hU.prod MeasurableSet.univ))]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal ε) ?_).trans_eq
      (by rw [lintegral_const,measure_univ,mul_one])
    intro x
    by_cases hx : x ∈ U
    · have hh := ENNReal.ofReal_le_ofReal (hf x hx)
      rw [ofReal_measureReal] at hh
      exact le_trans (measure_mono fun y hy => hy.1) hh
    · have hh : Prod.mk x ⁻¹' R = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hx hy.2.1
      change ρ (Prod.mk x ⁻¹' R) ≤ ENNReal.ofReal ε
      rw [hh,measure_empty]
      exact bot_le

theorem signal_choice (hl : 1 < P.ν^2*P.Phi) :
    ∃ α A t : ℝ, 0 < α ∧ α < 1 ∧ 0 < A ∧ P.ν * A < score P ∧
      1 / ((α*P.ν)*A) < t ∧ t < 1/√(1:ℝ) := by
  have hh : 1 < score P := by
    simpa only [score,sqrt_one] using (sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hl)
  have hn := P.strength
  obtain ⟨c,hc,hc'⟩ := exists_between hh
  have hc₀ := zero_lt_one.trans hc
  obtain ⟨α,hα,hα'⟩ := exists_between ((div_lt_iff₀ hc₀).mpr
    (show (1:ℝ) < 1*c by simpa))
  have ha := (div_lt_iff₀ hc₀).mp hα
  have hp : 0 < α := (by positivity : 0 < 1/c).trans hα
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_iff₀ (by positivity : 0 < α*c)).mpr
    (show (1:ℝ) < 1*(α*c) by simpa))
  refine ⟨α,c/P.ν,t,hp,hα',by positivity,?_,?_,by simpa⟩
  · rw [mul_div_cancel₀ _ hn.ne']
    exact hc'
  rw [mul_assoc,mul_div_cancel₀ _ hn.ne']
  exact ht

theorem signed_size (x : Draw n ℓ) (hz : Many z) :
    ‖signed x z‖^2 ≤ 2*(n:ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have ht (i : Fin n) : ‖signed x z i‖^2 ≤ 2 := by
    simp only [signed,WithLp.ofLp_toLp,Real.norm_eq_abs,abs_mul,PairCount.abs_bit,
      one_mul,sq_abs,Real.sq_sqrt (hz.1 i).1]
    exact (hz.1 i).2
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
    (sum_le_sum (s := univ) (fun i _ => ht i))

def centered (η : ℝ) (w : E p) := |‖w‖^2/p-1| ≤ min η (1/2)

theorem strong_projection (hν : 0 < ν) (hb : 1 ≤ b) (hs : Side n p b)
    (hw : centered η w) {v : E p} (hc : 0 < c) (hu : c*‖w‖ ≤ |⟪v,w⟫|) :
    √(ν * c^2 / (2*b)) ≤ √(ν/√((n:ℝ)*p)) * |⟪w,v⟫| := by
  have hb₀ := zero_lt_one.trans_le hb
  have hn := hs.hn
  have hp := hs.hp
  have hp₀ : 0 < (p:ℝ) := by positivity
  have hW : (p:ℝ)/2 ≤ ‖w‖^2 := by
    have hh := (neg_le_abs _).trans (le_trans hw (min_le_right _ _))
    have ht : (1:ℝ)/2 ≤ ‖w‖^2/p := by linarith
    linarith [(le_div_iff₀ hp₀).mp ht]
  have hN : √((n:ℝ)*p) ≤ b*p := by
    rw [sqrt_le_iff,mul_pow]
    exact ⟨by positivity,(mul_le_mul_of_nonneg_right hs.aspect hp₀.le).trans
      (by rw [mul_assoc,← sq]; gcongr; nlinarith)⟩
  rw [real_inner_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _))
  rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity),mul_pow]
  refine ⟨by positivity,?_⟩
  calc
    _ = ν/(b*p) * (c^2*((p:ℝ)/2)) := by field_simp
    _ ≤ _ := by gcongr

theorem centered_m (η : ℝ) : MeasurableSet {w : E p | centered η w} :=
  measurableSet_le (by fun_prop) measurable_const

theorem centered_prob (hb : 1 ≤ b) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ p, Side n p b →
    (stdGaussian (E p)).real {w | centered η w}ᶜ ≤ 1/(n:ℝ)^4 := by
  let a := min η (1/2)
  have ha : 0 < a := by unfold a; positivity
  have hb₀ := zero_lt_one.trans_le hb
  filter_upwards [Spike.gaussian_norm_tail hb (div_pos ha hb₀)] with n hn p hs
  refine le_trans (measureReal_mono ?_) (hn p hs.reverse)
  intro w hw
  have hp := hs.hp
  have hp' : (0:ℝ) < p := by positivity
  have h : a < |‖w‖^2/p-1| := lt_of_not_ge hw
  rw [div_sub_one hp'.ne',abs_div,abs_of_pos hp',lt_div_iff₀ hp'] at h
  change a/b * n < |‖w‖^2 - (p:ℝ)|
  refine lt_of_le_of_lt ?_ h
  rw [div_mul_eq_mul_div,div_le_iff₀ hb₀,mul_assoc,mul_comm (p:ℝ)]
  exact mul_le_mul_of_nonneg_left hs.aspect ha.le

end GraphClustering.Recovery
end
