module

public import PathWalkTrace
public import PathWalkLoadingDefs
public import PathWalkPoly
public import PathWalkDelta

/-! In the two-factor trace, a reversed pair contributes the leading
term. Every nonzero term left over has positive excess. The open form
of order one consists entirely of its leading term. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset GraphClustering.Path.Basis
open scoped Classical

variable {n L ℓ : ℕ} {H : ℝ} {F : Coeff n ℓ L 2}

def traceMatched (F : Coeff n ℓ L 2) : Coeff n ℓ L 2 :=
  fun p => if p 1 = revSeg (p 0) then F p else 0

def traceResidual (F : Coeff n ℓ L 2) : Coeff n ℓ L 2 :=
  fun p => if p 1 = revSeg (p 0) then 0 else F p

theorem Controlled.traceResidual (hc : Controlled none ∅ H F) (hH : 0 ≤ H) :
    Controlled none ∅ H (Walk.traceResidual F) := by
  constructor
  · intro p x g
    by_cases hp : p 1 = revSeg (p 0)
    · simp [Walk.traceResidual, hp]
      exact measurable_const
    · simpa [Walk.traceResidual, hp] using hc.measurable p x g
  · intro p x g u hu
    by_cases hp : p 1 = revSeg (p 0)
    · simpa [Walk.traceResidual, hp] using hH
    · simpa [Walk.traceResidual, hp] using hc.bounded p x g u hu
  · intro p u x g g' hg hg' he
    by_cases hp : p 1 = revSeg (p 0)
    · simp [Walk.traceResidual, hp]
    · simpa [Walk.traceResidual, hp] using hc.locality p u x g g' hg hg' he
  · intro p hp x g u
    by_cases he : p 1 = revSeg (p 0) <;> simp [Walk.traceResidual, he, hc.support p hp]

theorem traceResidual_support (e f : Candidate) (p : Family n L 2)
    (hp : ¬ 0 < excess p none ∅) (x : Fin n → Label ℓ) (g : Graph n) (u : Aux n ℓ) :
    traceResidual (Wraw false ![e,f]) p x g u = 0 := by
  by_cases h : p 1 = revSeg (p 0)
  · simp [traceResidual,h]
  rw [traceResidual, ite_eq_right h, Wraw]
  suffices connector false p (signSqrt x g u) = 0 by rw [this,zero_mul]
  by_cases hl : Linked p
  · have he : start (p 0) ≠ stop (p 1) :=
      fun hs => hp (nonmatched_excess (hl 0) hs.symm h)
    simp [connector, hl, he]
  · simp [connector, hl]

private theorem matched_sum (f : Family n L 2 → ℝ) :
    (∑ p : Family n L 2, if p 1 = revSeg (p 0) then f p else 0) =
      ∑ s : Seg n L, f ![s,revSeg s] := by
  rw [← sum_filter]
  have hp (p : Family n L 2) (h : p 1 = revSeg (p 0)) : p = ![p 0,revSeg (p 0)] := by
    funext i
    fin_cases i
    · rfl
    · exact h
  refine sum_bij (fun p _ => p 0) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro p p' q q' he
    exact (hp p (mem_filter.mp p').2).trans ((congrArg
      (fun s => ![s, revSeg s]) he).trans (hp q (mem_filter.mp q').2).symm)
  · intro s _
    exact ⟨![s,revSeg s], mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  · intro p h
    exact congrArg f (hp p (mem_filter.mp h).2)

private theorem single_sum (f : Family n L 1 → ℝ) :
    (∑ p, f p) = ∑ s, f (fun _ => s) := by
  refine sum_bij (fun p _ => p 0) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro p _ q _ he
    funext i
    rw [Subsingleton.elim i 0]
    exact he
  · exact fun s _ => ⟨fun _ => s, mem_univ _, rfl⟩
  · intro p _
    exact congrArg f (funext fun i => congrArg p (Subsingleton.elim i 0))

private theorem connector_pair (s : Seg n L) (z : Fin n → ℝ) :
    connector false ![s,revSeg s] z = 1 := by
  have hl : Linked ![s,revSeg s] := by
    intro i
    fin_cases i
    exact (start_revSeg _).symm
  have he : start s = stop (revSeg s) := (stop_revSeg _).symm
  rw [connector, ite_eq_left hl, ite_eq_right (by decide : ¬ false = true)]
  exact ite_eq_left he

private theorem values_none {K : ℕ} (η : Param ℓ) (t : Fin K → ℝ)
    (A : Coeff n ℓ L K) (p : Family n L K) (x : Fin n → Label ℓ)
    (g : Graph n) (u : Aux n ℓ) :
    values η none ∅ t A p x g u = A p x g u * ∏ k, weight η x g (t k) (p k) := by
  simp [values, indicator, extra]

theorem poly_trace_split (η : Param ℓ) (t : Fin 2 → ℝ) (F : Coeff n ℓ L 2)
    (d : Fin n → Draw n ℓ) :
    poly η none ∅ t F d =
      poly η none ∅ t (traceMatched F) d + poly η none ∅ t (traceResidual F) d := by
  simp only [poly, ← sum_add_distrib, values_none]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p 1 = revSeg (p 0) <;> simp [traceMatched,traceResidual,h]

theorem poly_matched (η : Param ℓ) (e f : Candidate) (L : ℕ) (d : Fin n → Draw n ℓ) :
    poly η none ∅ (fun k => (![e,f] k).t) (traceMatched (Wraw false ![e,f] (L:=L))) d / n =
      leadingTrace η e f L (sampler d) := by
  let E := ![e,f]
  let F := Wraw (L := L) (n := n) (ℓ := ℓ) false E
  let t := fun k => (E k).t
  have h (p : Family n L 2) :
      values η none ∅ t (traceMatched F) p (lbl d) (drawGraph d) (auxAt d) =
      if p 1 = revSeg (p 0) then values η none ∅ t F p (lbl d) (drawGraph d) (auxAt d)
      else 0 := by
    by_cases hp : p 1 = revSeg (p 0) <;> simp [values_none, traceMatched, hp]
  change poly η none ∅ t (traceMatched F) d / n = _
  simp only [poly,h,leadingTrace]
  rw [matched_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [values_none, show F = Wraw false E from rfl, Wraw, connector_pair, one_mul,
    Fin.prod_univ_two, Fin.prod_univ_two]
  let x := lbl d
  let g := drawGraph d
  change (coeff (Degree.degree g) e s * coeff (Degree.degree g) f (revSeg s)) *
    (weight η x g e.t s * weight η x g f.t (revSeg s)) =
    weight η x g e.t s * coeff (Degree.degree g) e s *
      (weight η x g f.t s * coeff (Degree.degree g) f s)
  rw [weight_revSeg, coeff_revSeg]
  ring

theorem poly_trace (η : Param ℓ) (e f : Candidate) (L : ℕ) (d : Fin n → Draw n ℓ) :
    poly η none ∅ (fun k => (![e,f] k).t) (Wraw false ![e,f] (L:=L)) d / n =
      leadingTrace η e f L (sampler d) +
      poly η none ∅ (fun k => (![e,f] k).t) (traceResidual (Wraw false ![e,f] (L:=L))) d / n := by
  rw [poly_trace_split,add_div,poly_matched]

private theorem sampler_signal (d : Fin n → Draw n ℓ) (i : Fin n) :
    vertexSignal (sampler d).1.1 (sampler d).2 i =
      signSqrt (lbl d) (drawGraph d) (auxAt d) i / Real.sqrt n := by
  simp only [vertexSignal,signal,Real.sqrt_div' _ (Nat.cast_nonneg n),← mul_div_assoc]
  rfl

theorem poly_open (η : Param ℓ) (e : Candidate) (L : ℕ) (d : Fin n → Draw n ℓ) :
    poly η none ∅ (fun _ : Fin 1 => e.t) (Wraw true (fun _ => e) (L:=L)) d / n =
      leadingOpen η e L (sampler d) := by
  rw [poly,single_sum,sum_div,leadingOpen]
  refine sum_congr rfl fun s _ => ?_
  have hl : Linked (fun _ : Fin 1 => s) := fun i => Fin.elim0 i
  rw [values_none,Wraw,connector,ite_eq_left hl,ite_eq_left rfl,
    Fin.prod_univ_one,Fin.prod_univ_one,sampler_signal,sampler_signal,
    div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  let x := lbl d
  let g := drawGraph d
  let z := signSqrt x g (auxAt d)
  change z (start s) * z (stop s) * coeff (Degree.degree g) e s * weight η x g e.t s / n =
    weight η x g e.t s * coeff (Degree.degree g) e s * (z (start s) * z (stop s) / n)
  ring

end GraphClustering.Path.Walk
end
