module

public import PathWalkMatrixEntry
public import PathWalkDelta

/-! The finite walk expansions of the untruncated, basis and erased forms
of Lemma 18. The edge products and vertex labels always refer to the
original graph. Only endpoint factors change after deletion. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

variable {n ℓ D L j : ℕ}

private theorem data_degree (η : Param ℓ) (a : Fin n → Basis.Draw n ℓ)
    (hg : Upper (Basis.drawGraph a)) :
    Path.degree (Basis.dataAt η (Basis.sampler a)) = Degree.degree (Basis.drawGraph a) :=
  funext (fromGraph_degree hg η _)

/-- The untruncated open and closed forms, including unequal candidates. -/
theorem statistic_expansion (opened : Bool) (η : Param ℓ) (L : ℕ)
    (e : Fin (j+1) → Candidate) (a : Fin n → Basis.Draw n ℓ)
    (hg : Upper (Basis.drawGraph a)) :
    Basis.statistic opened η L e (Basis.sampler a) =
      (∑ p : Fin (j+1) → Seg n L,
        Wraw opened e p (lbl a) (Basis.drawGraph a) (auxAt a) *
          ∏ k, weight η (lbl a) (Basis.drawGraph a) (e k).t (p k)) / n := by
  refine functional_expansion opened (Basis.sampler a)
    (fun k => Path.raw (Basis.dataAt η (Basis.sampler a)) L (e k))
    (fun k => coeff (Degree.degree (Basis.drawGraph a)) (e k))
    (fun k => weight η (lbl a) (Basis.drawGraph a) (e k).t) ?_
  intro k
  rw [raw_segments, data_degree η a hg]
  rfl

/-- A basis word fixes the endpoint degrees and length of each path. -/
theorem element_expansion (opened : Bool) (η : Param ℓ) (t₀ : ℝ)
    (r : Basis.Word (j+1) D L) (a : Fin n → Basis.Draw n ℓ)
    (hg : Upper (Basis.drawGraph a)) :
    Basis.element opened η t₀ r (Basis.sampler a) =
      (∑ p : Fin (j+1) → Seg n L,
        W opened r p (lbl a) (Basis.drawGraph a) (auxAt a) *
          ∏ k, weight η (lbl a) (Basis.drawGraph a) t₀ (p k)) / n := by
  refine functional_expansion opened (Basis.sampler a)
    (fun k => Basis.factor (Basis.dataAt η (Basis.sampler a)) t₀ (r k))
    (fun k => flag (Degree.degree (Basis.drawGraph a)) (r k))
    (fun _ => weight η (lbl a) (Basis.drawGraph a) t₀) ?_
  intro k
  rw [factor_segments, data_degree η a hg]
  rfl

variable [NeZero ℓ]

private theorem data_degree_drop (η : Param ℓ) (i : Fin n) (a : Fin n → Basis.Draw n ℓ)
    (hg : Upper (Basis.drawGraph a)) :
    Path.degree (Basis.dataAt η (Basis.sampler (Basis.dropBlock i a))) =
      Degree.degree (deleteVertex (Basis.drawGraph a) i) := by
  have hd : Upper (Basis.drawGraph (Basis.dropBlock i a)) := by
    rw [Basis.drawGraph_dropBlock]
    intro v w h
    unfold deleteVertex at h
    split at h
    · contradiction
    · exact hg v w h
  rw [data_degree η _ hd, Basis.drawGraph_dropBlock]

private theorem unscaled_drop (i : Fin n) (a : Fin n → Basis.Draw n ℓ) (v : Fin n)
    (hv : v ≠ i) :
    unscaled (Basis.sampler (Basis.dropBlock i a)) v =
      signSqrt (lbl a) (deleteVertex (Basis.drawGraph a) i) (auxAt a) v := by
  simp [unscaled, Basis.sampler, Basis.drawType_dropBlock hv, Basis.dropBlock, hv, signSqrt,
    lbl, auxAt]
  split <;> simp_all

private theorem connector_drop (opened : Bool) (p : Fin (j+1) → Seg n L)
    (i : Fin n) (a : Fin n → Basis.Draw n ℓ) (hh : ∀ k, ¬ hit (p k) i) :
    connector opened p (unscaled (Basis.sampler (Basis.dropBlock i a))) =
      connector opened p (signSqrt (lbl a) (deleteVertex (Basis.drawGraph a) i) (auxAt a)) := by
  have h₀ : start (p 0) ≠ i := fun h => hh 0 ⟨0, h⟩
  have h₁ : stop (p (Fin.last j)) ≠ i := fun h => hh _ ⟨Fin.last _, h⟩
  rw [connector, unscaled_drop i a _ h₀, unscaled_drop i a _ h₁]
  rfl

/-- The deleted form only keeps segments avoiding i. At their endpoints
the tables are read at the new degrees, while every centered weight uses
the original graph. -/
theorem erasedElement_expansion (opened : Bool) (η : Param ℓ) (t₀ : ℝ)
    (r : Basis.Word (j+1) D L) (i : Fin n) (a : Fin n → Basis.Draw n ℓ)
    (hg : Upper (Basis.drawGraph a)) :
    Basis.erasedElement opened η t₀ r i a =
      (∑ p : Fin (j+1) → Seg n L,
        Wdeleted opened r p (lbl a) (Basis.drawGraph a) (auxAt a) i *
          ∏ k, weight η (lbl a) (Basis.drawGraph a) t₀ (p k)) / n := by
  let v := Basis.sampler (Basis.dropBlock i a)
  let f (k : Fin (j+1)) (s : Seg n L) :=
    if hit s i then (0 : ℝ) else flag (Degree.degree (deleteVertex (Basis.drawGraph a) i)) (r k) s
  refine (functional_expansion opened v
    (fun k => Basis.partFactor (Basis.dataAt η v) t₀ i (r k) true)
    f (fun _ => weight η (lbl a) (Basis.drawGraph a) t₀) ?_).trans ?_
  · intro k
    unfold v
    rw [Basis.partFactor_dropBlock, partFactorAt_segments, data_degree_drop η i a hg]
    rfl
  apply congrArg (· / (n : ℝ))
  refine sum_congr rfl fun p _ => ?_
  unfold Wdeleted
  by_cases hh : ∀ k, ¬ hit (p k) i
  · unfold v
    rw [connector_drop opened p i a hh]
  · push Not at hh
    obtain ⟨k,hk⟩ := hh
    have he : (∏ l, f l (p l)) = 0 := prod_eq_zero (mem_univ k) (ite_eq_left hk)
    rw [he, mul_zero, mul_zero]

/-- The two expansions have identical edge factors, including the factors
on absent edges. Their difference is supported by the changed coefficients. -/
theorem difference_expansion (opened : Bool) (η : Param ℓ) (t₀ : ℝ)
    (r : Basis.Word (j+1) D L) (i : Fin n) (a : Fin n → Basis.Draw n ℓ)
    (hg : Upper (Basis.drawGraph a)) :
    Basis.element opened η t₀ r (Basis.sampler a) - Basis.erasedElement opened η t₀ r i a =
      (∑ p : Fin (j+1) → Seg n L,
        (W opened r p (lbl a) (Basis.drawGraph a) (auxAt a) -
          Wdeleted opened r p (lbl a) (Basis.drawGraph a) (auxAt a) i) *
          ∏ k, weight η (lbl a) (Basis.drawGraph a) t₀ (p k)) / n := by
  rw [element_expansion opened η t₀ r a hg, erasedElement_expansion opened η t₀ r i a hg,
    ← sub_div, ← sum_sub_distrib]
  simp only [sub_mul]

end GraphClustering.Path.Walk
end
