module

public import PressureSecond

/-! Match the labelled half-edge calculation to the vertex product. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.Degree GraphClustering.PairTest
open scoped ENNReal
variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {P : Population ℓ}
variable {d : Fin n → ℕ} {v : Fin n → ℝ}
variable {m : ℕ} {s : Fin n → Bool} {j : Fin n → Label ℓ}
variable {τ σ K L ε γ M : ℝ}


abbrev Stub (d : Fin n → ℕ) := Σ i, Fin (d i)
def size (d : Fin n → ℕ) := ∑ i, d i
def tag (d : Fin n → ℕ) (s : Fin n → Bool) (j : Fin n → Label ℓ) (i : Stub d) : Color :=
  (s i.1,(j i.1).2)

def interactionSum (v : Fin n → ℝ) (b : ℝ)
    (s : Fin n → Bool) (j : Fin n → Label ℓ) (t : Fin n → ℝ) :=
  ∑ i, b*v i*√(t i)*spin (s i,(j i).2)

theorem stub_card (d : Fin n → ℕ) : Fintype.card (Stub d) = size d := by
  simp [Stub,Fintype.card_sigma,size]

theorem sum_stub (d : Fin n → ℕ) (f : Fin n → ℝ) :
    ∑ i : Stub d, f i.1 = ∑ i, (d i:ℝ)*f i := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem size_cast (d : Fin n → ℕ) : (size d:ℝ) = ∑ i, (d i:ℝ) := by simp [size]

def paired (d : Fin n → ℕ) (s : Fin n → Bool) (k : ℕ) (ρ b x : ℝ)
    (v : Fin n → ℝ) (j : Fin n → Label ℓ) (t : Fin n → ℝ) :=
  exp (value ρ k (tag d s j) x) * exp (interactionSum v b s j t)

theorem paired_eq (hm : 2*m = size d) (hx : |x| < 1)
    (s : Fin n → Bool) (ρ b : ℝ) (v : Fin n → ℝ) (j : Fin n → Label ℓ)
    (t : Fin n → ℝ) :
    paired d s m ρ b x v j t = monoProd d v x b s j t *
      exp (-((∑ i, (d i:ℝ))/2)*log (penalty ρ x)) := by
  have hm' : ((∑ i, (d i:ℝ))/2) = m := by
    rw [← size_cast,← hm,Nat.cast_mul,Nat.cast_ofNat]; ring
  have hf (c : Color) : 0 < factor x c := (sub_pos.mpr hx).trans_le
    (factor_range (sub_pos.mpr hx) (show |x| ≤ 1-(1-|x|) by linarith) c).1
  rw [paired,value,hm',sub_eq_add_neg,exp_add,mul_right_comm,neg_mul,interactionSum,monoProd]
  simp only [mono,prod_mul_distrib]
  congr 2
  · rw [show (∑ i, log (factor x (tag d s j i))) = ∑ i,
        (d i:ℝ)*log (factor x (s i,(j i).2)) from
      sum_stub d (fun i => log (factor x (s i,(j i).2))),Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [exp_natCast_mul,exp_log (hf _)]
  · exact Real.exp_sum _ _

theorem postMean_paired [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hm : 2*m = size d) (hx : |x| < 1) (s : Fin n → Bool) (ρ b : ℝ) (v : Fin n → ℝ) :
    postMean P d (fun j t => ENNReal.ofReal (paired d s m ρ b x v j t)) =
      ENNReal.ofReal (integrated (given P) d v ρ b x) := by
  simp only [paired_eq hm hx,integrated,ENNReal.ofReal_mul' (exp_pos _).le,
    ← postMean_prod hδ hη d v hx.le b s,postMean,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← sum_mul]

theorem integrated_nonneg (P : Population ℓ) (d : Fin n → ℕ) (v : Fin n → ℝ)
    (ρ b : ℝ) (hx : |x| ≤ 1) :
    0 ≤ integrated (given P) d v ρ b x :=
  mul_nonneg (prod_nonneg fun _ _ => integral_nonneg (signed_nonneg _ hx _ _)) (exp_pos _).le

theorem paired_measurable (d : Fin n → ℕ) (s : Fin n → Bool)
    (m : ℕ) (ρ b x : ℝ) (v : Fin n → ℝ) (j : Fin n → Label ℓ) :
    Measurable (fun t => ENNReal.ofReal (paired d s m ρ b x v j t)) := by
  apply Measurable.ennreal_ofReal
  unfold paired interactionSum
  fun_prop

theorem postMean_sum {ι : Type} (P : Population ℓ) (d : Fin n → ℕ)
    (S : Finset ι) (F : ι → (Fin n → Label ℓ) → (Fin n → ℝ) → ℝ≥0∞)
    (hF : ∀ i, ∀ j, Measurable (F i j)) :
    postMean P d (fun j t => ∑ i ∈ S, F i j t) = ∑ i ∈ S, postMean P d (F i) := by
  unfold postMean
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun j _ => ?_
  rw [lintegral_finsetSum _ (fun i _ => hF i j),mul_sum]

theorem postMean_add (P : Population ℓ) (d : Fin n → ℕ)
    {F G : (Fin n → Label ℓ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : ∀ j, Measurable (F j)) :
    postMean P d (fun j t => F j t + G j t) = postMean P d F + postMean P d G := by
  unfold postMean
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [lintegral_add_left (hF j),mul_add]

def pairedMesh (d : Fin n → ℕ) (s : Fin n → Bool) (m : ℕ) (ρ b : ℝ)
    (v : Fin n → ℝ) (j : Fin n → Label ℓ) (t : Fin n → ℝ) :=
  ∑ i ∈ mesh ρ n, (ENNReal.ofReal (paired d s m ρ b (node n i) v j t) +
    ENNReal.ofReal (paired d s m ρ b (-node n i) v j t))

theorem postMean_mesh [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hm : 2*m = size d) (hn : 0 < n) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (s : Fin n → Bool) (b : ℝ) (v : Fin n → ℝ) :
    postMean P d (pairedMesh d s m ρ b v) =
      ENNReal.ofReal (meshSum ρ n (integrated (given P) d v ρ b)) := by
  have hh (i) (hi : i ∈ mesh ρ n) : |node n i| < 1 := by
    rw [abs_of_nonneg (node_nonneg _ _)]
    exact (node_le hn hr hi).trans_lt hr'
  have hu (i) (hi : i ∈ mesh ρ n) : |-node n i| < 1 := by rw [abs_neg]; exact hh i hi
  have hv (x : ℝ) (hx : |x| < 1) := integrated_nonneg P d v ρ b hx.le
  unfold pairedMesh meshSum symmetricEval
  rw [postMean_sum P d (mesh ρ n) (fun i j t =>
      ENNReal.ofReal (paired d s m ρ b (node n i) v j t) +
      ENNReal.ofReal (paired d s m ρ b (-node n i) v j t)) (fun i j =>
      (paired_measurable d s m ρ b (node n i) v j).add
      (paired_measurable d s m ρ b (-node n i) v j)),
    ENNReal.ofReal_sum_of_nonneg (fun i hi => add_nonneg (hv _ (hh i hi)) (hv _ (hu i hi)))]
  refine sum_congr rfl fun i hi => ?_
  rw [postMean_add P d (fun j => paired_measurable d s m ρ b (node n i) v j),
    postMean_paired hδ hη hm (hh i hi),postMean_paired hδ hη hm (hu i hi),
    ENNReal.ofReal_add (hv _ (hh i hi)) (hv _ (hu i hi))]

end GraphClustering.Pressure
end
