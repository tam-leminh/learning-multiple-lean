module

public import ReplicateModel
public import AngleEnvelope

/-! Joint angular comparison in Proposition 29, before integrating any score or test. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {G X : Type} [MeasurableSpace X]
variable {Ω : Type} [MeasurableSpace Ω]
variable {P Q : Model G X n p} {g : Fin m → G}
variable {f k : Cut G X m n p}

def both (P Q : Model G X n p) (f k : Cut G X m n p) (g : Fin m → G) (x z : Fin m → X) :=
  ∫⁻ Z, f g (x,Z + means Q z) * k g (z,Z + means P x) ∂standard m n p

def pairWeight (P Q : Model G X n p) (o : G) (u : X × X) :=
  (P.a o u.1 * Q.a o u.2) * ex ⟪P.M u.1, Q.M u.2⟫

def angle (P Q : Model G X n p) (_ : G) (u : X × X) := scaled (P.w u.1) (Q.w u.2)

def angles (P Q : Model G X n p) (x z : Fin m → X) := fun i => scaled (P.w (x i)) (Q.w (z i))

theorem mpairWeight (P Q : Model G X n p) (o : G) : Measurable (pairWeight P Q o) := by
  have h : Continuous (fun t : Data n p × Data n p => ⟪t.1,t.2⟫) := by fun_prop
  exact (((P.ma o).comp measurable_fst).mul ((Q.ma o).comp measurable_snd)).mul
    (mex (h.measurable.comp ((P.mM.comp measurable_fst).prodMk (Q.mM.comp measurable_snd))))

theorem mangle (P Q : Model G X n p) (o : G) : Measurable (angle P Q o) := by
  have h : Measurable (fun u : X × X => (P.w u.1, Q.w u.2)) :=
    (P.mw.comp measurable_fst).prodMk (Q.mw.comp measurable_snd)
  change Measurable ((Function.uncurry (scaled (p := p))) ∘ fun u : X × X => (P.w u.1,Q.w u.2))
  exact mscaled.comp h

theorem integrated (P Q : Model G X n p) (hf : Good f) (hk : Good k)
    (g : Fin m → G) (x z : Fin m → X) :
    (∫⁻ Y, term P f g Y x * term Q k g Y z ∂standard m n p) =
      (∏ i, pairWeight P Q (g i) (x i,z i)) * both P Q f k g x z := by
  let u := means P x
  let v := means Q z
  let F := fun Y => f g (x,Y-u) * k g (z,Y-v)
  have hF : Measurable F := (mcut hf g x u).mul (mcut hk g z v)
  have hm (w : ArrayData m n p) :
      Measurable (fun Y : ArrayData m n p => ∏ i, likelihood (w i) (Y i)) :=
    measurable_fun_prod _ fun i _ => mlike measurable_const (measurable_pi_apply i)
  have he := lintegral_const_mul (μ := standard m n p) (weight P g x * weight Q g z)
    (((hm u).mul (hm v)).mul hF)
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr
    intro Y
    simp only [term,Pi.mul_apply,F,u,v,means]
    ac_rfl
  simp only [Pi.mul_apply]
  rw [pi_kernel u v hF]
  have hv (Z : ArrayData m n p) : F (Z + (u + v)) =
      f g (x,Z + v) * k g (z,Z + u) := by
    unfold F
    rw [← add_assoc,add_sub_cancel_right,add_right_comm,add_sub_cancel_right]
  simp only [hv,both,weight,pairWeight,prod_mul_distrib,u,v,means,mul_assoc]


variable {ψ : (Fin m → ℝ) → ℝ≥0∞}

def Retained (P : Model G X n p) (g : Fin m → G) (x : Fin m → X) :=
  ∀ i, P.a (g i) (x i) ≠ 0

def Barrier (P Q : Model G X n p) (f k : Cut G X m n p) (ψ : (Fin m → ℝ) → ℝ≥0∞) :=
  ∀ g x z, Retained P g x → Retained Q g z →
    both P Q f k g x z ≤ ψ (angles P Q x z)

theorem bound_fixed (hf : Good f) (hk : Good k) (h : Barrier P Q f k ψ)
    (g : Fin m → G) (x z : Fin m → X) :
    (∫⁻ Y, term P f g Y x * term Q k g Y z ∂standard m n p) ≤
      (∏ i, pairWeight P Q (g i) (x i,z i)) * ψ (angles P Q x z) := by
  rw [integrated P Q hf hk]
  by_cases hP : Retained P g x
  · by_cases hQ : Retained Q g z
    · exact mul_le_mul_right (h g x z hP hQ) _
    · unfold Retained at hQ
      push Not at hQ
      obtain ⟨i,hi⟩ := hQ
      rw [prod_eq_zero (mem_univ i) (by simp [pairWeight,hi]),zero_mul,zero_mul]
  · unfold Retained at hP
    push Not at hP
    obtain ⟨i,hi⟩ := hP
    rw [prod_eq_zero (mem_univ i) (by simp [pairWeight,hi]),zero_mul,zero_mul]


variable [MeasurableSpace G] [Fintype G] [MeasurableSingletonClass G]
variable {q : Measure G}
variable {l Δ C c : ℝ}

/-- The input from a single network. The weight already includes the
Gaussian cross term but no score or residual test. -/
structure Single (q : Measure G) (P Q : Model G X n p) (l Δ C c : ℝ) where
  d : ℝ → ℝ≥0∞
  md : Measurable d
  image : Image q P.μ Q.μ (pairWeight P Q) (angle P Q) (volume.withDensity d)
  support : Supported p d
  bound : ∀ y, d y ≤ envelope l Δ C c n p y

def axis (p : ℕ) : Measure ℝ := volume.restrict (Set.Icc 0 (√p))

instance finite_axis (p : ℕ) : IsFiniteMeasure (axis p) := by unfold axis; infer_instance

theorem supported_density {d : ℝ → ℝ≥0∞} (h : Supported p d) :
    (axis p).withDensity d = volume.withDensity d := by
  ext s hs
  rw [withDensity_apply _ hs,withDensity_apply _ hs,← lintegral_indicator hs,
    ← lintegral_indicator hs,axis,← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ Set.Icc 0 (√p)
  · exact Set.indicator_of_mem hy _
  · by_cases h' : y ∈ s <;> simp [hy,h',h y hy]

theorem finite_envelope (l Δ C c : ℝ) (n p : ℕ) (y : ℝ) : envelope l Δ C c n p y ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)

theorem sigma_density (μ : Measure ℝ) [SigmaFinite μ] {d : ℝ → ℝ≥0∞} (h : ∀ y, d y ≠ ⊤) :
    SigmaFinite (μ.withDensity d) := by
  have he : (fun y => ((d y).toNNReal : ℝ≥0∞)) = d := funext fun y => ENNReal.coe_toNNReal (h y)
  exact he ▸ (SigmaFinite.withDensity (μ := μ) (fun y => (d y).toNNReal))

theorem iid_density (μ : Measure ℝ) [SigmaFinite μ] {d : ℝ → ℝ≥0∞} (hd : Measurable d)
    (h : ∀ y, d y ≠ ⊤) (hψ : Measurable ψ) :
    (∫⁻ y, ψ y ∂iid m (μ.withDensity d)) =
      ∫⁻ y, (∏ i, d (y i)) * ψ y ∂iid m μ := by
  have := sigma_density μ h
  have he := pi_density (fun _ : Fin m => μ) (fun _ => μ.withDensity d)
    (d := fun _ => d) (fun _ => hd) (fun _ _ hs => (withDensity_apply d hs).symm)
  rw [iid,← he]
  exact lintegral_withDensity_eq_lintegral_mul _
    (measurable_fun_prod _ fun i _ => hd.comp (measurable_pi_apply i)) hψ

theorem joint [IsProbabilityMeasure q] (s : Single q P Q l Δ C c)
    (hf : Good f) (hk : Good k) (hψ : Measurable ψ) (h : Barrier P Q f k ψ) :
    I q P Q f k ≤
    ∫⁻ y, (∏ i, envelope l Δ C c n p (y i)) * ψ y ∂iid m (axis p) := by
  have hd : ∀ y, s.d y ≠ ⊤ :=
    fun y => ne_top_of_le_ne_top (finite_envelope l Δ C c n p y) (s.bound y)
  have := sigma_density volume hd
  have he := tensor (mpairWeight P Q) (mangle P Q) s.image hψ
  rw [product_int q P Q hf hk]
  refine le_trans ?_ (le_trans he.le ?_)
  · apply lintegral_mono
    intro g
    apply lintegral_mono
    intro x
    exact lintegral_mono (bound_fixed hf hk h g x)
  rw [← supported_density s.support,iid_density _ s.md hd hψ]
  exact lintegral_mono fun y =>
    mul_le_mul_left (Finset.prod_le_prod (fun i _ => s.bound (y i))) _


end GraphClustering.Replicate
end
