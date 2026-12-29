module

public import ReplicateImage
public import ThreeMarginal

/-! Densities of observations after joint restrictions on latents and residual matrices. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {G X : Type} [MeasurableSpace X]
variable {Ω : Type} [MeasurableSpace Ω]

/-- The finite context is the shared visible graph and auxiliary data, or a
singleton for the three-group experiment. The weight includes the initial cut. -/
structure Model (G X : Type) [MeasurableSpace X] (n p : ℕ) where
  μ : G → Measure X
  prob : ∀ o, IsProbabilityMeasure (μ o)
  a : G → X → ℝ≥0∞
  ma : ∀ o, Measurable (a o)
  M : X → Data n p
  mM : Measurable M
  w : X → E p
  mw : Measurable w

attribute [instance] Model.prob

/-- The second argument of the test contains the residual under this law. -/
abbrev Cut (G X : Type) (m n p : ℕ) :=
  (Fin m → G) → (Fin m → X) × ArrayData m n p → ℝ≥0∞

def Good (f : Cut G X m n p) := ∀ g, Measurable (f g)

def means (P : Model G X n p) (x : Fin m → X) : ArrayData m n p := fun i => P.M (x i)

def weight (P : Model G X n p) (g : Fin m → G) (x : Fin m → X) := ∏ i, P.a (g i) (x i)

def term (P : Model G X n p) (f : Cut G X m n p) (g : Fin m → G)
    (Y : ArrayData m n p) (x : Fin m → X) :=
  weight P g x * ((∏ i, likelihood (P.M (x i)) (Y i)) * f g (x,Y - means P x))

def L (P : Model G X n p) (f : Cut G X m n p) (g : Fin m → G) (Y : ArrayData m n p) :=
  ∫⁻ x, term P f g Y x ∂draws P.μ g


variable {P Q : Model G X n p} {g : Fin m → G}
variable {f k : Cut G X m n p}

theorem mmeans (P : Model G X n p) : Measurable (means P (m := m)) :=
  Measurable.of_eval fun i => P.mM.comp (measurable_pi_apply i)

theorem mweight (P : Model G X n p) (g : Fin m → G) : Measurable (weight P g) :=
  measurable_fun_prod _ fun i _ => (P.ma (g i)).comp (measurable_pi_apply i)

theorem mterm (P : Model G X n p) (hf : Good f) (g : Fin m → G)
    {x : Ω → Fin m → X} {Y : Ω → ArrayData m n p} (hx : Measurable x) (hY : Measurable Y) :
    Measurable (fun u => term P f g (Y u) (x u)) := by
  have hi (i : Fin m) : Measurable (fun u => likelihood (P.M (x u i)) (Y u i)) :=
    mlike (P.mM.comp ((measurable_pi_apply i).comp hx)) ((measurable_pi_apply i).comp hY)
  exact ((mweight P g).comp hx).mul ((measurable_fun_prod _ fun i _ => hi i).mul
    ((hf g).comp (hx.prodMk (hY.sub ((mmeans P).comp hx)))))

theorem mL (P : Model G X n p) (hf : Good f) (g : Fin m → G) :
    Measurable (L P f g) :=
  Measurable.lintegral_prod_right' (mterm P hf g measurable_snd measurable_fst)

theorem mcut (hf : Good f) (g : Fin m → G) (x : Fin m → X) (u : ArrayData m n p) :
    Measurable (fun Y => f g (x,Y - u)) :=
  (hf g).comp (measurable_const.prodMk (measurable_id.sub measurable_const))

theorem observation (P : Model G X n p) (hf : Good f) (g : Fin m → G)
    {F : ArrayData m n p → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ Y, L P f g Y * F Y ∂standard m n p) =
      ∫⁻ x, weight P g x *
        (∫⁻ Z, f g (x,Z) * F (Z + means P x) ∂standard m n p) ∂draws P.μ g := by
  refine (Three.mix_swap (draws P.μ g) (standard m n p) (term P f g)
    (mterm P hf g measurable_snd measurable_fst) hF).trans ?_
  apply lintegral_congr
  intro x
  let u := means P x
  have hm : Measurable (fun Y => f g (x,Y-u)*F Y) := (mcut hf g x u).mul hF
  have ht : Measurable (fun Y : ArrayData m n p =>
      (∏ i, likelihood (u i) (Y i)) * (f g (x,Y-u)*F Y)) :=
    (measurable_fun_prod _ fun i _ => mlike measurable_const (measurable_pi_apply i)).mul hm
  refine Eq.trans ?_ ((lintegral_const_mul (μ := standard m n p) (weight P g x) ht).trans ?_)
  · exact lintegral_congr fun Y => by simp only [term,u,means,mul_assoc]
  rw [pi_shift u hm]
  simp only [add_sub_cancel_right,u]

theorem product_swap (P Q : Model G X n p) (hf : Good f) (hk : Good k) (g : Fin m → G) :
    (∫⁻ Y, L P f g Y * L Q k g Y ∂standard m n p) =
      ∫⁻ x, ∫⁻ z, ∫⁻ Y, term P f g Y x * term Q k g Y z
        ∂standard m n p ∂draws Q.μ g ∂draws P.μ g := by
  refine Eq.trans ?_ (Three.triple_swap (draws P.μ g) (draws Q.μ g) (standard m n p)
    (fun r => term P f g r.2.2 r.1 * term Q k g r.2.2 r.2.1)
    ((mterm P hf g measurable_fst measurable_snd.snd).mul
      (mterm Q hk g measurable_snd.fst measurable_snd.snd))).symm
  apply lintegral_congr
  intro Y
  exact (lintegral_lintegral_mul
    (mterm P hf g measurable_id (measurable_const (a := Y))).aemeasurable
    (mterm Q hk g measurable_id (measurable_const (a := Y))).aemeasurable).symm

abbrev View (G : Type) (m n p : ℕ) := (Fin m → G) × ArrayData m n p

abbrev reference [MeasurableSpace G] (q : Measure G) (m n p : ℕ) :=
  (iid m q).prod (standard m n p)

def density (P : Model G X n p) (f : Cut G X m n p) (r : View G m n p) := L P f r.1 r.2

theorem is_product [MeasurableSpace G] (q : Measure G) [IsProbabilityMeasure q] (m n p : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow G (Data n p) (Fin m))
      (iid m (q.prod (stdGaussian (Data n p)))) (reference q m n p) :=
  measurePreserving_arrowProdEquivProdArrow _ _ _ _ _


variable [MeasurableSpace G] [Fintype G] [MeasurableSingletonClass G]
variable {q : Measure G}

theorem mdensity (P : Model G X n p) (hf : Good f) :
    Measurable (density P f) :=
  measurable_from_prod_countable_right (mL P hf)

theorem marginal (q : Measure G) (P : Model G X n p) (hf : Good f)
    {F : View G m n p → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, density P f r * F r ∂reference q m n p) =
      ∫⁻ g, ∫⁻ x, weight P g x *
        (∫⁻ Z, f g (x,Z) * F (g,Z + means P x) ∂standard m n p)
        ∂draws P.μ g ∂iid m q := by
  refine (lintegral_prod _ ((mdensity P hf).mul hF).aemeasurable).trans ?_
  exact lintegral_congr fun g => observation P hf g (F := fun Y => F (g,Y))
    (hF.comp (measurable_const.prodMk measurable_id))

def I (q : Measure G) (P Q : Model G X n p) (f k : Cut G X m n p) :=
  ∫⁻ r, density P f r * density Q k r ∂reference q m n p

theorem product_int (q : Measure G) (P Q : Model G X n p) (hf : Good f) (hk : Good k) :
    I q P Q f k =
      ∫⁻ g, ∫⁻ x, ∫⁻ z, ∫⁻ Y, term P f g Y x * term Q k g Y z
        ∂standard m n p ∂draws Q.μ g ∂draws P.μ g ∂iid m q := by
  refine (lintegral_prod _ ((mdensity P hf).mul (mdensity Q hk)).aemeasurable).trans ?_
  exact lintegral_congr fun g => product_swap P Q hf hk g


end GraphClustering.Replicate
end
