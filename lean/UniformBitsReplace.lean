module

public import UniformBits
public import PathColorDPCoupling

/-! Replacing the chosen finite bijections by little-endian encodings changes
only a permutation of the fair input words. -/

@[expose] public section
open Finset
namespace GraphClustering.UniformBits
open GraphSample
variable {j k n m L R T : ℕ}
open Path.Color (Trial Bits Draws avg)

def firstColor (z : Path.Color.Word j) (d : Fin (j+1)) : Fin (j+1) :=
  Sum.elim id (fun _ => d) (wordCode j z)

def draw : {T : ℕ} → Trial j T → Fin (j+1) → Fin (j+1)
  | 0, _, d => d
  | _+1, z, d => firstColor (z 0) (draw (Fin.tail z) d)

def bitDraws (z : Bits n L R T) : Draws n L R :=
  fun k i v => draw (z k i v) 0

noncomputable section
open Filter MeasureTheory Replicate
open scoped ENNReal Classical

def colorWord (j : ℕ) := (wordCode j).trans (Path.Color.wordCode j).symm

def colorBits (n L R T : ℕ) : Bits n L R T ≃ Bits n L R T where
  toFun z k i v t := colorWord _ (z k i v t)
  invFun z k i v t := (colorWord _).symm (z k i v t)
  left_inv z := by funext k i v t; exact (colorWord _).symm_apply_apply _
  right_inv z := by funext k i v t; exact (colorWord _).apply_symm_apply _

theorem firstColor_eq (z : Path.Color.Word j) (d : Fin (j+1)) :
    firstColor z d = Path.Color.firstColor (colorWord j z) d := by
  simp [firstColor,Path.Color.firstColor,colorWord]

theorem draw_eq (z : Trial j T) (d : Fin (j+1)) :
    draw z d = Path.Color.draw (fun t => colorWord j (z t)) d := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [draw,Path.Color.draw,firstColor_eq,ih]
    rfl

theorem bitDraws_eq (z : Bits n L R T) :
    bitDraws z = Path.Color.bitDraws (colorBits n L R T z) := by
  funext k i v
  exact draw_eq _ _

theorem color_replace (n L R T : ℕ) (f : Draws n L R → ℝ) :
    avg (fun z : Bits n L R T => f (bitDraws z)) =
      avg (fun z : Bits n L R T => f (Path.Color.bitDraws z)) := by
  simp_rw [bitDraws_eq]
  exact Path.Color.avg_equiv (colorBits n L R T) (fun z => f (Path.Color.bitDraws z))

theorem bitDraws_tv (T : ℕ) (E : Set (Draws n L R)) :
    |avg (fun z : Bits n L R T => if bitDraws z ∈ E then 1 else 0) -
      avg (fun C : Draws n L R => if C ∈ E then 1 else 0)| ≤ Path.Color.bitError n L R T := by
  rw [color_replace n L R T (fun C => if C ∈ E then 1 else 0)]
  exact Path.Color.bitDraws_tv T E

def postWord (n : ℕ) := (index n).trans (BitPosterior.index n).symm

theorem postWord_preserving (n : ℕ) :
    MeasurePreserving (postWord n) (BitPosterior.words n) (BitPosterior.words n) := by
  have h := measurable_of_countable (postWord n)
  refine ⟨h,Measure.ext_of_singleton fun z => ?_⟩
  rw [Measure.map_apply h (measurableSet_singleton z)]
  have he : postWord n ⁻¹' {z} = {(postWord n).symm z} := by
    ext w
    exact (postWord n).eq_symm_apply.symm
  rw [he,BitPosterior.words_mass,BitPosterior.words_mass]

def postBits (m n : ℕ) (z : BitPosterior.Bits m n) : BitPosterior.Bits m n :=
  fun i v => postWord n (z i v)

theorem postBits_preserving (m n : ℕ) :
    MeasurePreserving (postBits m n) (BitPosterior.law m n) (BitPosterior.law m n) :=
  iid_map (iid_map (postWord_preserving n) n) m

def point (z : BitPosterior.Word n) : ℝ := readWord (n^3) z / (BitPosterior.N n:ℝ)

theorem point_eq (z : BitPosterior.Word n) :
    point z = BitPosterior.point (postWord n z) := by
  simp only [point,BitPosterior.point,postWord,Equiv.trans_apply,Equiv.apply_symm_apply,left,
    BitPosterior.q,sum_const,Fin.card_Iio,nsmul_eq_mul]
  rw [index_val,readWord_eq]
  ring

open Inference Degree
variable {ℓ p : ℕ} [NeZero ℓ]

def complete (F : Classes ℓ) (w : Data m n p × BitPosterior.Bits m n) :
    GraphSearch.Obs m n p ℓ :=
  GraphSample.complete F (w.1,fun i j => point (w.2 i j))

theorem complete_eq (F : Classes ℓ) (w : Data m n p × BitPosterior.Bits m n) :
    complete F w = BitPosterior.complete F (w.1,postBits m n w.2) := by
  simp only [complete,point_eq]
  rfl

theorem post_replace (F : Classes ℓ) (μ : Measure (Data m n p)) [SFinite μ]
    {E : Set (GraphSearch.Obs m n p ℓ)} (hE : MeasurableSet E) :
    (μ.prod (BitPosterior.law m n)) (complete F ⁻¹' E) =
      (μ.prod (BitPosterior.law m n)) (BitPosterior.complete F ⁻¹' E) := by
  have hp := (MeasurePreserving.id μ).prod (postBits_preserving m n)
  have he : complete F (m := m) (n := n) (p := p) =
      BitPosterior.complete F ∘ Prod.map id (postBits m n) := funext (complete_eq F)
  rw [he,Set.preimage_comp]
  exact hp.measure_preimage ((BitPosterior.measurable_complete F) hE).nullMeasurableSet

theorem transfer (F : Classes ℓ) (μ : Measure (Data m n p)) [IsProbabilityMeasure μ]
    {E : Set (GraphSearch.Obs m n p ℓ)} (hE : MeasurableSet E) :
    (μ.prod (BitPosterior.law m n)) (complete F ⁻¹' E) ≤
      (μ.prod (iid m (coins n))) (GraphSample.complete F ⁻¹' E) + BitPosterior.cost m n ℓ := by
  rw [post_replace F μ hE]
  exact BitPosterior.transfer F μ hE

end

end GraphClustering.UniformBits
