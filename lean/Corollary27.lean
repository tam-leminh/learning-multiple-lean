module

public import ProbeTestRates

/-! Corollary 27. A test of the observed matrix with both error guarantees. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {b B r : ℝ} {H : Op n} {a : Spike n p}
variable {t : Design b B} (e : Start p)


def Design.falseAlarm (t : Design b B) (r : ℝ) (H : Op n) (e : Start p) :=
  sample n e {z | t.reject r H z.1 z.2}

def Design.miss (t : Design b B) (r : ℝ) (H : Op n) (e : Start p) (a : Spike n p) :=
  sample n e {z | ¬ t.reject r H z.1 (z.2+a.mat)}

def Aligned (e : Start p) (u : E p) (r : ℝ) := ∀ᵐ x ∂e.ρ, Angle u x r

theorem false_alarm (w : Window t n r) (hs : Side n p b) (hH : Sym H)
    (ht : |tr (H^2)/n - 1| ≤ t.tune.ω*r) :
    t.falseAlarm r H e ≤ 2 * t.decay n r := by
  obtain ⟨hn,hp⟩ := w.scale.small hs
  have hu := null26 t.tune hs hH w.pos w.small ht hn.le hp.le e
    (Subset.refl _) (by norm_num : (0:ℝ) < 1/32)
  rw [card_range] at hu
  refine (measure_mono ?_).trans (hu.trans (mul_le_mul_right w.energy_bound _))
  intro z hz
  have h₀ : t.stepsAt r * r^2 / 16 <
      statistic (clip r t.tune.D H) (range (t.stepsAt r)) z.1 z.2 := hz
  refine le_trans ?_ (h₀.le.trans (le_abs_self _))
  linarith [mul_nonneg (show (0:ℝ) ≤ t.stepsAt r by positivity) (sq_nonneg r)]

theorem signal_miss (w : Window t n r) (h : Inputs a H b t.tune.ω r)
    (hs : |a.rate H - 1| ≤ B*r) (he : Aligned e a.t r) :
    t.miss r H e a ≤ (24*ENNReal.ofReal t.rate⁻¹ + 4) * t.decay n r := by
  let d := regime h w.scale
  let μ := (trial d e).law
  let R := {z | ¬ Recursion d e (1/16) z}
  let F := {z | ∃ j ≤ d.m, d.r/4 ≤ |fluctuation d e z j|}
  let Y := {z | EnergyMiss d e (range d.m) (1/32) z}
  have he' : ∀ᵐ z ∂μ, Angle d.a.t z.1 d.r :=
    Measure.quasiMeasurePreserving_fst.ae he
  have ht : t.miss r H e a ≤ μ (R ∪ F ∪ Y) := by
    apply measure_mono_ae
    filter_upwards [he'] with z hz
    intro h'
    by_contra hf
    simp only [R,F,Y,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_exists,
      not_and,not_le] at hf
    exact h' ((w.short h hs).reject hf.1.1 hz hf.1.2 hf.2)
  let q := 12 * ENNReal.ofReal t.rate⁻¹ * t.decay n r
  have hr : μ R ≤ q := ((signal26 h w.scale e).recursion).trans w.charge_bound
  have hf : μ F ≤ 2*t.decay n r :=
    (fluctuation_bound d e (by have := d.rpos; positivity : 0 < d.r/4)).trans
      (mul_le_mul_right w.noise_bound _)
  have hy : μ Y ≤ q + 2*t.decay n r := by
    have hy := energy_bound d e (Subset.refl _) (by norm_num : (0:ℝ) < 1/32)
    rw [card_range] at hy
    exact hy.trans (add_le_add w.charge_bound (mul_le_mul_right w.energy_bound _))
  refine (ht.trans (measure_union_le _ _)).trans ?_
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hr hf)) hy).trans_eq ?_
  unfold q
  ring

theorem reject_bound (w : Window t n r) (h : Inputs a H b t.tune.ω r)
    (hs : |a.rate H - 1| ≤ B*r) (he : Aligned e a.t r) :
    t.falseAlarm r H e + t.miss r H e a ≤ t.total n r := by
  rw [t.total_eq]
  refine (add_le_add (false_alarm e w h.toSide h.symm h.second)
    (signal_miss e w h hs he)).trans_eq ?_
  ring

theorem null_bound (w : Window t n r) (hs : Side n p b) (hH : Sym H)
    (ht : |tr (H^2)/n - 1| ≤ t.tune.ω*r) :
    t.falseAlarm r H e ≤ t.total n r := by
  rw [t.total_eq]
  exact (false_alarm e w hs hH ht).trans (mul_le_mul_left
    ((by norm_num : (2:ℝ≥0∞) ≤ 6).trans (le_add_self)) _)

/-- The test takes the observed weight, starting direction and data. Its
coefficient and scale range are chosen before either model is supplied. -/
structure TestGuarantee (t : Design b B) : Prop where
  scale : 0 < t.topScale
  exponent : 0 < t.rate
  constant : 0 < t.prefactor
  measurable : ∀ {n p : ℕ} (r : ℝ),
    MeasurableSet {z : Op n × E p × Rect n p | t.reject r z.1 z.2.1 z.2.2}
  power : ∀ {n p : ℕ} {a : Spike n p} {H : Op n} {r : ℝ} (e : Start p),
    Inputs a H b t.tune.ω r → |a.rate H - 1| ≤ B*r → Aligned e a.t r →
    (n:ℝ)^(-(1/3:ℝ)) ≤ r → r ≤ t.topScale →
    t.falseAlarm r H e + t.miss r H e a ≤ t.total n r
  null : ∀ {n p : ℕ} {H : Op n} {r : ℝ} (e : Start p),
    Side n p b → Sym H → |tr (H^2)/n - 1| ≤ t.tune.ω*r →
    (n:ℝ)^(-(1/3:ℝ)) ≤ r → r ≤ t.topScale → t.falseAlarm r H e ≤ t.total n r

theorem test_guarantee (t : Design b B) : TestGuarantee t := by
  refine ⟨t.top_pos,t.rate_pos,t.prefactor_pos,?_,?_,?_⟩
  · intro n p r
    exact t.observable measurable_fst measurable_snd.fst measurable_snd.snd r
  · intro n p a H r e h hs he hr ht
    exact reject_bound e (root_window t h.hn hr ht) h hs he
  · intro n p H r e hs hH ht hr hu
    exact null_bound e (root_window t hs.hn hr hu) hs hH ht

/-- Corollary 27, (101), with A = 1. Any tuning from Lemma 26 works.
The null case only requires the second trace condition. -/
theorem corollary27 (c : Tuning b (1/16)) (hp : 0 < B) :
    ∃ t : Design b B, t.tune = c ∧ TestGuarantee t := by
  obtain ⟨t,ht⟩ := design_exists c hp
  exact ⟨t,ht,test_guarantee t⟩

theorem corollary27_exists (hb : 2 ≤ b) (hp : 0 < B) :
    ∃ t : Design b B, TestGuarantee t := by
  obtain ⟨c⟩ := tuning_exists hb (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨t,_,ht⟩ := corollary27 c hp
  exact ⟨t,ht⟩

end GraphClustering.Probe
end
