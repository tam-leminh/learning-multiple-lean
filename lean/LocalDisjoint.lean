module

public import LocalAtom
public import LocalOverlapBase
public import LocalLimits

/-! Disjoint placements form a single pattern on the disjoint sum. The
external degree requirements remain unchanged on each side. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter GraphClustering.Degree
open scoped Classical Topology
namespace GraphClustering.LocalLaw

variable {V : Type} {n ℓ : ℕ}

private def doubleEdge : ((V × V) ⊕ (V × V)) ↪ ((V ⊕ V) × (V ⊕ V)) where
  toFun := Sum.elim (fun e => (Sum.inl e.1, Sum.inl e.2)) (fun e => (Sum.inr e.1, Sum.inr e.2))
  inj' := by
    rintro (⟨a,b⟩|⟨a,b⟩) (⟨c,d⟩|⟨c,d⟩) <;> simp

private lemma double_inl (e : V × V) :
    doubleEdge (Sum.inl e) = (Sum.inl e.1,Sum.inl e.2) := rfl

private lemma double_inr (e : V × V) :
    doubleEdge (Sum.inr e) = (Sum.inr e.1,Sum.inr e.2) := rfl

private def duplicate (E : Finset (V × V)) : Finset ((V ⊕ V) × (V ⊕ V)) :=
  (E.disjSum E).map doubleEdge

private lemma duplicate_card (E : Finset (V × V)) :
    (duplicate E).card = E.card + E.card := by
  rw [duplicate, card_map, card_disjSum]

private lemma duplicate_simple {E : Finset (V × V)} (h : Simple E) : Simple (duplicate E) := by
  intro e he hsw
  obtain ⟨a,ha,rfl⟩ := mem_map.mp he
  have hswap : ∀ a : (V × V) ⊕ (V × V),
      (doubleEdge a).swap = doubleEdge (Sum.map Prod.swap Prod.swap a) := by
    rintro (a | a) <;> rfl
  rw [hswap, duplicate, Finset.mem_map'] at hsw
  rcases a with a | a
  · exact h a (inl_mem_disjSum.mp ha) (inl_mem_disjSum.mp hsw)
  · exact h a (inr_mem_disjSum.mp ha) (inr_mem_disjSum.mp hsw)

private def lhsPlace (f : V ⊕ V ↪ Fin n) : V ↪ Fin n := Function.Embedding.inl.trans f
private def rhsPlace (f : V ⊕ V ↪ Fin n) : V ↪ Fin n := Function.Embedding.inr.trans f

private lemma duplicate_edges (E : Finset (V × V)) (f : V ⊕ V ↪ Fin n) (g : Graph n) :
    (∀ e ∈ edges (duplicate E) f, g e = true) ↔
      (∀ e ∈ edges E (lhsPlace f), g e = true) ∧
      (∀ e ∈ edges E (rhsPlace f), g e = true) := by
  simp only [edges, duplicate, forall_mem_image, forall_mem_map]
  constructor
  · intro h
    exact ⟨fun _ he => h (Sum.inl _) (inl_mem_disjSum.mpr he),
      fun _ he => h (Sum.inr _) (inr_mem_disjSum.mpr he)⟩
  · rintro ⟨h₁,h₂⟩ (a | a) ha
    · exact h₁ (inl_mem_disjSum.mp ha)
    · exact h₂ (inr_mem_disjSum.mp ha)

private lemma duplicate_occurs [DecidableEq V] (E : Finset (V × V)) (d : V → ℕ)
    (f : V ⊕ V ↪ Fin n) (g : Graph n) :
    occurs (duplicate E) (Sum.elim d d) f g ↔
      occurs E d (lhsPlace f) g ∧ occurs E d (rhsPlace f) g := by
  have hd₁ (i : V) : degreeIn (duplicate E) (Sum.inl i) = degreeIn E i := by
    simp only [degreeIn, duplicate, sum_map, sum_disjSum, double_inl, double_inr]
    simp
  have hd₂ (i : V) : degreeIn (duplicate E) (Sum.inr i) = degreeIn E i := by
    simp only [degreeIn, duplicate, sum_map, sum_disjSum, double_inl, double_inr]
    simp
  simp only [occurs, duplicate_edges, Sum.forall, Sum.elim_inl, Sum.elim_inr, hd₁, hd₂]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩, fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

private lemma duplicate_mass [Fintype V] (η : Param ℓ) (τ : ℝ) (E : Finset (V × V))
    (d : V → ℕ) (x : V ⊕ V → Label ℓ) :
    limitMass η τ (duplicate E) (Sum.elim d d) x =
      limitMass η τ E d (x ∘ Sum.inl) * limitMass η τ E d (x ∘ Sum.inr) := by
  simp only [limitMass, Fintype.prod_sum_type, duplicate, prod_map, prod_disjSum,
    double_inl, double_inr, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  ring

private def duplicate_test (F : (V → Label ℓ) → ℝ) (x : V ⊕ V → Label ℓ) : ℝ :=
  F (x ∘ Sum.inl) * F (x ∘ Sum.inr)

private lemma duplicate_sum [Fintype V] [DecidableEq V] (η : Param ℓ) (τ : ℝ)
    (E : Finset (V × V)) (d : V → ℕ) (F : (V → Label ℓ) → ℝ) :
    (∑ x, limitMass η τ (duplicate E) (Sum.elim d d) x * duplicate_test F x) =
      (∑ x, limitMass η τ E d x * F x)^2 := by
  rw [sq, sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V V (Label ℓ)) _ _ fun x => ?_
  rw [duplicate_mass, duplicate_test, mul_mul_mul_comm]
  rfl

private lemma disjoint_bijection {j : ℕ} (P : Placement j n → Placement j n → ℝ) :
    (∑ f, ∑ u, if SharesVertex f u then 0 else P f u) =
      ∑ b : Fin (j+1) ⊕ Fin (j+1) ↪ Fin n, P (lhsPlace b) (rhsPlace b) := by
  let A := univ.filter (fun a : Placement j n × Placement j n => ¬SharesVertex a.1 a.2)
  have hfilter : (∑ a ∈ A, P a.1 a.2) = ∑ f, ∑ u, if SharesVertex f u then 0 else P f u := by
    rw [show A = _ from rfl, sum_filter, Fintype.sum_prod_type]
    simp
  rw [← hfilter]
  symm
  refine sum_bij (fun b _ => (lhsPlace b,rhsPlace b)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨i,l,h⟩
    have hh : Sum.inl i = (Sum.inr l : Fin (j+1) ⊕ Fin (j+1)) := b.injective h
    contradiction
  · intro b _ c _ he
    apply Function.Embedding.ext
    rintro (i|i)
    · exact DFunLike.congr_fun (congrArg Prod.fst he) i
    · exact DFunLike.congr_fun (congrArg Prod.snd he) i
  · rintro ⟨f,u⟩ ha
    have h : ¬SharesVertex f u := (mem_filter.mp ha).2
    have hinj : Function.Injective (Sum.elim f u) := by
      rintro (i|i) (l|l) he
      · exact congrArg Sum.inl (f.injective he)
      · exact (h ⟨i,l,he⟩).elim
      · exact (h ⟨l,i,he.symm⟩).elim
      · exact congrArg Sum.inr (u.injective he)
    exact ⟨⟨_,hinj⟩,mem_univ _,rfl⟩

variable {τ : ℝ} {η : Param ℓ}

private lemma duplicate_avg (a : Atom) (F : (Fin (a.1+1) → Label ℓ) → ℝ)
    (b : Fin (a.1+1) ⊕ Fin (a.1+1) ↪ Fin n) :
    jointAvg η τ (fun z g =>
      (if occurs (duplicate (line a.1)) (Sum.elim a.2 a.2) b g then 1 else 0) *
      duplicate_test F (z ∘ b)) =
    jointAvg η τ (fun z g => hit a (lhsPlace b) g * F (z ∘ lhsPlace b) *
      (hit a (rhsPlace b) g * F (z ∘ rhsPlace b))) := by
  congr 1
  funext z g
  rw [duplicate_occurs, hit, hit]
  have hF : duplicate_test F (z ∘ b) = F (z ∘ lhsPlace b) * F (z ∘ rhsPlace b) := rfl
  rw [hF]
  by_cases h₁ : occurs (line a.1) a.2 (lhsPlace b) g <;>
    by_cases h₂ : occurs (line a.1) a.2 (rhsPlace b) g <;> simp [h₁,h₂]

/-- The two placements are disjoint, yet their occurring degrees may
depend on common edges. Applying the limit to their union accounts for
this dependence before the limiting expression factors. -/
theorem disjoint_limit (hk : KernelLimit η τ) (a : Atom)
    (F : (Fin (a.1+1) → Label ℓ) → ℝ) :
    Tendsto (fun n : ℕ => (∑ f : Place a n, ∑ u : Place a n, if SharesVertex f u then 0 else
      jointAvg η τ (fun z g => hit a f g * F (z ∘ f) * (hit a u g * F (z ∘ u)))) / (n:ℝ)^2)
      atTop (𝓝 ((∑ x, limitMass η τ (line a.1) a.2 x * F x)^2)) := by
  have hc : (duplicate (line a.1)).card + 2 =
      Fintype.card (Fin (a.1+1) ⊕ Fin (a.1+1)) := by
    rw [duplicate_card, line_card, Fintype.card_sum, Fintype.card_fin]
    omega
  have hl := pattern_limit hk _ (duplicate_simple (line_simple a.1))
    (Sum.elim a.2 a.2) (duplicate_test F) 2 hc
  rw [duplicate_sum] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  apply congrArg (fun t : ℝ => t / (n:ℝ)^2)
  exact (sum_congr rfl fun b _ => duplicate_avg (η := η) (τ := τ) a F b).trans
    (disjoint_bijection (j := a.1) (n := n) (fun f u => jointAvg η τ
      (fun z g => hit a f g * F (z ∘ f) * (hit a u g * F (z ∘ u))))).symm

end GraphClustering.LocalLaw
end
