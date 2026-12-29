module

public import PathRawBits
public import GraphBitLookup

/-! Compute any fixed histogram fit and the auxiliary propensities from observed graph bits and posterior words. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphSample GraphClustering.Cycle.Compute
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Path.Raw

variable {n ℓ j : ℕ} [NeZero ℓ]
variable {Ω : Type} {S : Set (Ω → ℝ)} {g : Ω → Graph n} {w : Ω → Words n j}

abbrev Histogram (ℓ : ℕ) := Fin (2*ℓ) → ℝ

def histogramGrid (n ℓ : ℕ) : Finset (Histogram ℓ) :=
  univ.image fun t : Fin (2*ℓ) → Fin (n+1) => fun i => (t i : ℕ) / (n:ℝ)

def tableCost (b : ℕ) := b * (b * 3 + 2)

omit [NeZero ℓ] in
theorem histogram_size : (histogramGrid n ℓ).card ≤ (n+1)^(2*ℓ) := by
  apply card_image_le.trans
  simp

omit [NeZero ℓ] in
theorem histogram_mem (g : Graph n) : histogram ℓ g ∈ histogramGrid n ℓ := by
  let t : Fin (2*ℓ) → Fin (n+1) := fun k =>
    ⟨(univ.filter fun i => Degree.degree g i = k.val).card,
      Nat.lt_succ_of_le ((card_filter_le ..).trans_eq (Fintype.card_fin _))⟩
  refine mem_image.mpr ⟨t,mem_univ _,?_⟩
  funext i
  simp only [histogram,freq,t, sum_boole]

def freqCost (n : ℕ) := n * (tableCost (n^2+1) + 1) + 1

theorem freq_fits (hn : 0 < n)
    (hg : ∀ v, (fun x => (Degree.degree (g x) v : ℝ)) ∈ S) (k : ℕ) :
    Fits S (freqCost n) (fun x => freq k (g x)) := by
  have h (v : Fin n) : Fits S (tableCost (n^2+1))
      (fun x => if Degree.degree (g x) v = k then (1:ℝ) else 0) :=
    BitPosterior.table (a := fun x => Degree.degree (g x) v) (card_range (n^2+1)).le
      (fun x => mem_range.mpr (Nat.lt_succ_of_le (BitPosterior.degree_le (g x) v)))
      (fun _ _ hne => ⟨Nat.cast,hg v,fun he => hne (Nat.cast_injective he)⟩)
      (fun d => if d = k then 1 else 0)
  have hsum := Fits.sum_univ _ h
  rw [Fintype.card_fin] at hsum
  exact hsum.div (Fits.const S (n:ℝ)) (fun _ => by positivity)

omit [NeZero ℓ] in
theorem fit_lookup
    (hh : ∀ i, (fun x => histogram ℓ (g x) i) ∈ S) (r : Histogram ℓ → ℝ) :
    Fits S (tableCost ((n+1)^(2*ℓ))) (fun x => r (histogram ℓ (g x))) := by
  refine BitPosterior.table histogram_size (fun x => histogram_mem (g x)) ?_ r
  intro u v hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact ⟨fun y => y i,hh i,hi⟩

def fitCost (ℓ n : ℕ) := n*n^2 + 2*ℓ*freqCost n + (2*ℓ)*tableCost ((n+1)^(2*ℓ))

omit [NeZero ℓ] in
/-- Each fitted parameter is a literal on the polynomially many
histograms. This includes the constant function for a known law. -/
theorem fit_registers (f : Histogram ℓ → Param ℓ) (hn : 0 < n)
    (hg : ∀ e, (fun x => Path.bit (g x e)) ∈ S) :
    ∃ T, Run S (fitCost ℓ n) 0 T ∧
      (∀ v, (fun x => (Degree.degree (g x) v:ℝ)) ∈ T) ∧
      BitPosterior.FitInputs T (fun x => f (histogram ℓ (g x))) := by
  have h := FitsAll.of_fits (fun v x => (Degree.degree (g x) v:ℝ)) (BitPosterior.degree_fits hg)
  rw [Fintype.card_fin] at h
  obtain ⟨U,hu,hdeg⟩ := h
  have hh := FitsAll.of_fits (fun i x => histogram ℓ (g x) i)
    (fun i => freq_fits hn hdeg i.val)
  rw [Fintype.card_fin] at hh
  obtain ⟨V,hv,huv,hist⟩ := hu.extendAll hh (Set.Subset.refl _)
  let item (a : Bool × Fin ℓ) (t : Histogram ℓ) :=
    if a.1 then (f t).1 a.2 else (f t).2 a.2
  have hf := FitsAll.of_fits (fun a x => item a (histogram ℓ (g x)))
    (fun a => fit_lookup hist (item a))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hf
  obtain ⟨T,ht,hvt,hf'⟩ := hv.extendAll hf (Set.Subset.refl _)
  exact ⟨T,ht,fun v => hvt (huv (hdeg v)),
    fun i => hf' (true,i),fun i => hf' (false,i)⟩

def data (f : Histogram ℓ → Param ℓ) (g : Graph n) (z : Words n j) : Path.Data n :=
  let η := f (histogram ℓ g)
  fromGraph η g (drawBits η g z)

def keys (ℓ n j : ℕ) := (n+1)^(2*ℓ) * ((n^2+1) * (2*((n^j)^3+1)))

theorem auxiliary_fits (f : Histogram ℓ → Param ℓ)
    (hη : BitPosterior.FitInputs S (fun x => f (histogram ℓ (g x))))
    (v : Fin n) (hd : (fun x => (Degree.degree (g x) v:ℝ)) ∈ S)
    (hz : BitPosterior.WordInputs S (fun x => w x v)) :
    Fits S (tableCost (keys ℓ n j)) (fun x => (data f (g x) (w x)).aux v) := by
  let T := (histogramGrid n ℓ).image f
  let U : Finset (BitPosterior.Key ℓ (n^j)) := T ×ˢ (range (n^2+1) ×ˢ univ)
  have hU : U.card ≤ keys ℓ n j := by
    rw [show U = T ×ˢ (range (n^2+1) ×ˢ univ) from rfl,card_product,card_product,
      card_range,card_univ]
    exact Nat.mul_le_mul (card_image_le.trans histogram_size)
      (Nat.mul_le_mul_left _ (BitPosterior.N_bounds _).2)
  let r (x : BitPosterior.Key ℓ (n^j)) :=
    x.1.2 (sample (posterior x.1 x.2.1) (BitPosterior.point x.2.2)) / mean x.1
  exact BitPosterior.table (a := fun x => (f (histogram ℓ (g x)),Degree.degree (g x) v,w x v))
    hU (fun x => mem_product.mpr ⟨mem_image_of_mem _ (histogram_mem (g x)),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (BitPosterior.degree_le _ _)),
        mem_univ _⟩⟩) (BitPosterior.separates hη hd hz) r

theorem centered_fits (f : Histogram ℓ → Param ℓ) (hn : 0 < n)
    (hη : BitPosterior.FitInputs S (fun x => f (histogram ℓ (g x))))
    (hg : ∀ e, (fun x => Path.bit (g x e)) ∈ S)
    (hw : ∀ v, (fun x => (data f (g x) (w x)).aux v) ∈ S) (a b : Fin n) :
    Fits S (2*ℓ+5) (fun x => centered (data f (g x) (w x)) a b) := by
  have hd : Fits S (2*ℓ) (fun x => mean (f (histogram ℓ (g x)))) := by
    have hh := Fits.sum_univ
      (fun i x => (f (histogram ℓ (g x))).1 i * (f (histogram ℓ (g x))).2 i)
      (fun i => (Fits.input (hη.weight i)).mul (Fits.input (hη.rate i)))
    simpa only [Fintype.card_fin, mean, zero_add, one_add_one_eq_two, Nat.mul_comm ℓ] using hh
  have ha := (Fits.input (hg (a,b))).add (Fits.input (hg (b,a)))
  have hh := ((hd.mul (Fits.input (hw a))).mul (Fits.input (hw b))).div
    (Fits.const S (n:ℝ)) (fun _ => by positivity)
  exact (ha.sub hh).mono (by omega)

def centerCost (ℓ n j : ℕ) :=
  fitCost ℓ n + n * tableCost (keys ℓ n j) + n^2 * (2*ℓ+5)

/-- All centered entries are computed once and shared across interactions. -/
theorem center_registers (f : Histogram ℓ → Param ℓ) (hn : 0 < n)
    (hg : ∀ e, (fun x => Path.bit (g x e)) ∈ S)
    (hw : ∀ v, BitPosterior.WordInputs S (fun x => w x v)) :
    ∃ T, Run S (centerCost ℓ n j) 0 T ∧
      ∀ a b, (fun x => centered (data f (g x) (w x)) a b) ∈ T := by
  obtain ⟨U,hu,hdeg,hη⟩ := fit_registers f hn hg
  have ha := FitsAll.of_fits (fun v x => (data f (g x) (w x)).aux v)
    (fun v => auxiliary_fits f hη v (hdeg v) (fun i => hu.inputs (hw v i)))
  rw [Fintype.card_fin] at ha
  obtain ⟨V,hv,huv,haux⟩ := hu.extendAll ha (Set.Subset.refl _)
  have hη' : BitPosterior.FitInputs V (fun x => f (histogram ℓ (g x))) :=
    ⟨fun i => huv (hη.weight i),fun i => huv (hη.rate i)⟩
  have hh := FitsAll.of_fits
    (fun a : Fin n × Fin n => fun x => centered (data f (g x) (w x)) a.1 a.2)
    (fun a => centered_fits f hn hη' (fun e => hv.inputs (hg e)) haux a.1 a.2)
  rw [Fintype.card_prod,Fintype.card_fin,← sq] at hh
  obtain ⟨T,ht,_,hfinal⟩ := hv.extendAll hh (Set.Subset.refl _)
  exact ⟨T,ht,fun a b => hfinal (a,b)⟩

end GraphClustering.Path.Raw
end
