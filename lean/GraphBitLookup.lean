module

public import GraphBitPosterior
public import PathColorCircuitBits
public import UniformFitJoint

/-! Fitted posterior probabilities and auxiliary types by exact real arithmetic.
The finite table depends only on the class and shape. Its fixed real literals
are available in the straight-line model of Lemma 31. No entry depends on a
supplied parameter or on the instance being evaluated. Construction of the
table from the dimensions is outside this circuit size bound. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.GraphSample.BitPosterior
open Degree Inference Cycle.Compute
variable {ℓ n m : ℕ} [NeZero ℓ] {Ω : Type} {S : Set (Ω → ℝ)}

/-- A table having at most D distinct keys needs only field operations.
For each pair of different keys one of the supplied registers separates them. -/
theorem table {X : Type} {T : Finset X} {D : ℕ} {a : Ω → X}
    (hD : T.card ≤ D) (ha : ∀ x, a x ∈ T)
    (hs : ∀ u v : X, u ≠ v → ∃ f : X → ℝ, (fun x => f (a x)) ∈ S ∧ f u ≠ f v)
    (r : X → ℝ) : Fits S (D * (D * 3 + 2)) (fun x => r (a x)) := by
  choose! f hf using hs
  let G (u v y : X) := (f u v y - f u v v) / (f u v u - f u v v)
  let L (u y : X) := ∏ v ∈ T.erase u, G u v y
  have he (u y : X) (hy : y ∈ T) : L u y = if y = u then 1 else 0 := by
    split_ifs with h
    · subst y
      refine prod_eq_one fun v hv => ?_
      exact div_self (sub_ne_zero.mpr (hf _ _ (mem_erase.mp hv).1.symm).2)
    · exact prod_eq_zero (mem_erase.mpr ⟨h,hy⟩) (by simp [G])
  have hL (u : X) : Fits S (D * 3) (fun x => L u (a x)) := by
    refine (Fits.prod (T.erase u) (fun v x => G u v (a x)) (b := 2) ?_).mono
      (Nat.mul_le_mul_right _ ((card_erase_le ..).trans hD))
    intro v hv
    obtain ⟨h₁,h₂⟩ := hf u v (mem_erase.mp hv).1.symm
    exact ((Fits.input h₁).sub (Fits.const S _)).div (Fits.const S _)
      (fun _ => sub_ne_zero.mpr h₂)
  refine ((Fits.sum T (fun u x => r u * L u (a x))
    (fun u _ => (Fits.const S _).mul (hL u))).mono ?_).congr ?_
  · rw [zero_add, add_assoc]
    exact Nat.mul_le_mul_right _ hD
  intro x
  simp [he _ _ (ha x),ha x]

abbrev Key (ℓ n : ℕ) := Param ℓ × ℕ × Word n

/-- The fitted probabilities and rates are outputs of the arithmetic degree fit. -/
structure FitInputs (S : Set (Ω → ℝ)) (η : Ω → Param ℓ) : Prop where
  weight : ∀ i, (fun x => (η x).1 i) ∈ S
  rate : ∀ i, (fun x => (η x).2 i) ∈ S

def WordInputs (S : Set (Ω → ℝ)) (z : Ω → Word n) : Prop :=
  ∀ i, (fun x => Path.Color.bit (z x i)) ∈ S

omit [NeZero ℓ] in
theorem separates {η : Ω → Param ℓ} {k : Ω → ℕ} {z : Ω → Word n}
    (hη : FitInputs S η) (hk : (fun x => (k x:ℝ)) ∈ S) (hz : WordInputs S z)
    (u v : Key ℓ n) (hu : u ≠ v) :
    ∃ f : Key ℓ n → ℝ, (fun x => f (η x,k x,z x)) ∈ S ∧ f u ≠ f v := by
  by_cases hw : u.1.1 = v.1.1
  · by_cases hr : u.1.2 = v.1.2
    · by_cases ha : u.2.1 = v.2.1
      · have hb : u.2.2 ≠ v.2.2 := fun h => hu (Prod.ext (Prod.ext hw hr) (Prod.ext ha h))
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
        refine ⟨fun x => Path.Color.bit (x.2.2 i), hz i, ?_⟩
        cases h₁ : u.2.2 i <;> cases h₂ : v.2.2 i <;> simp_all [Path.Color.bit]
      · exact ⟨fun x => x.2.1, hk, fun h => ha (Nat.cast_injective h)⟩
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
      exact ⟨fun x => x.1.2 i, hη.rate i, hi⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    exact ⟨fun x => x.1.1 i, hη.weight i, hi⟩

def gridCoeff (F : Classes ℓ) :=
  (NetFit.scale F.δ F.R * NetFit.scale F.δ F.R * 2) ^ (2*ℓ-1)

def keyCount (F : Classes ℓ) (n : ℕ) :=
  gridCoeff F * n^(2*ℓ-1) * ((n^2+1) * (2*(n^3+1)))

def lookupCost (F : Classes ℓ) (n : ℕ) := keyCount F n * (keyCount F n * 3 + 2)

variable {F : Classes ℓ} {g : Ω → Graph n} {k : Ω → ℕ} {z : Ω → Word n}

/-- All table literals are fixed before the inputs. The same polynomial-size
grid works for all observed graphs. The degree allowance n² also covers
Boolean arrays outside the model support. -/
theorem lookup (hn : 0 < n)
    (hη : FitInputs S (fun x => CandidateNet.fit F (g x)))
    (hk : (fun x => (k x:ℝ)) ∈ S) (hb : ∀ x, k x ≤ n^2)
    (hz : WordInputs S z) (r : Key ℓ n → ℝ) :
    Fits S (lookupCost F n) (fun x => r (CandidateNet.fit F (g x), k x, z x)) := by
  have hbox : {η : Param ℓ | InBox F.δ F.R η}.Nonempty :=
    F.nonempty.mono fun _ hη => F.box _ hη
  obtain ⟨_,T,hT,_,he⟩ := UniformFit.fit_grid F.positive (CandidateNet.limits F).1 hbox n hn
  let U : Finset (Key ℓ n) := T ×ˢ (range (n^2+1) ×ˢ univ)
  have hc : U.card ≤ keyCount F n := by
    rw [show U = T ×ˢ (range (n^2+1) ×ˢ univ) from rfl, card_product, card_product,
      card_range, card_univ]
    exact Nat.mul_le_mul hT (Nat.mul_le_mul_left _ (N_bounds n).2)
  exact table hc (fun x => mem_product.mpr ⟨he _, mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hb x)), mem_univ _⟩⟩) (separates hη hk hz) r

theorem degree_le (g : Graph n) (i : Fin n) : degree g i ≤ n^2 := by
  have h (e : Edge n) : (if (e.1 = i ∨ e.2 = i) ∧ g e = true then 1 else 0) ≤ 1 := by
    split <;> omega
  exact (sum_le_sum (s := univ) (fun e _ => h e)).trans_eq (by simp [Edge, sq])

theorem degree_fits {g : Ω → Graph n}
    (hg : ∀ e, (fun x => Path.bit (g x e)) ∈ S) (i : Fin n) :
    Fits S (n^2) (fun x => (degree (g x) i:ℝ)) := by
  let f (e : Edge n) (x : Ω) := if e.1 = i ∨ e.2 = i then Path.bit (g x e) else 0
  have hm (e : Edge n) : Fits S 0 (f e) := by
    unfold f
    by_cases h : e.1 = i ∨ e.2 = i
    · simp only [h, ↓reduceIte]
      exact Fits.input (hg e)
    · simp only [h, ↓reduceIte]
      exact Fits.const S 0
  refine ((Fits.sum_univ f hm).mono (by simp [Edge,sq])).congr ?_
  intro x
  rw [degree,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [f,Path.bit]
  split_ifs <;> simp_all

/-- The degree used by the endpoint functions agrees with the observed degree
on upper-triangular graphs. Its formula here also handles arbitrary arrays. -/
def pathDegree (g : Graph n) (i : Fin n) : ℕ :=
  (univ.filter fun j => Path.bit (g (i,j)) + Path.bit (g (j,i)) = 1).card

omit [NeZero ℓ] in
theorem pathDegree_eq (η : Param ℓ) (g : Graph n) (a : Fin n → Fin ℓ) (i : Fin n) :
    pathDegree g i = Path.degree (Path.fromGraph η g a) i := rfl

theorem pathDegree_le (g : Graph n) (i : Fin n) : pathDegree g i ≤ n^2 := by
  have h : pathDegree g i ≤ n :=
    (card_filter_le ..).trans_eq (Fintype.card_fin _)
  exact h.trans (Nat.le_self_pow (by decide) n)

theorem pathDegree_fits (hg : ∀ e, (fun x => Path.bit (g x e)) ∈ S) (i : Fin n) :
    Fits S (n*5) (fun x => (pathDegree (g x) i:ℝ)) := by
  let f (j : Fin n) (x : Ω) := Path.bit (g x (i,j)) + Path.bit (g x (j,i)) -
    2 * (Path.bit (g x (i,j)) * Path.bit (g x (j,i)))
  have hf (j : Fin n) : Fits S 4 (f j) := by
    have a := Fits.input (hg (i,j))
    have b := Fits.input (hg (j,i))
    exact (a.add b).sub ((Fits.const S 2).mul (a.mul b))
  refine ((Fits.sum_univ f hf).mono (by simp)).congr ?_
  intro x
  unfold pathDegree
  rw [← sum_boole]
  refine sum_congr rfl fun j _ => ?_
  cases h₁ : g x (i,j) <;> cases h₂ : g x (j,i) <;> norm_num [f,Path.bit,h₁,h₂]

abbrev Words (n : ℕ) := Fin n → Word n

def draws (F : Classes ℓ) (g : Graph n) (z : Words n) :=
  draw F g (fun i => point (z i))

def data (F : Classes ℓ) (g : Graph n) (z : Words n) :=
  Path.fromGraph (CandidateNet.fit F g) g (draws F g z)

/-- Posterior probabilities for the sampling and the degree functions,
indicators of the selected type, and the selected auxiliary propensity. -/
inductive Slot (ℓ : ℕ)
  | probability (i : Fin ℓ)
  | endpoint (i : Fin ℓ)
  | selected (i : Fin ℓ)
  | propensity
deriving Fintype

def output (F : Classes ℓ) (g : Graph n) (z : Words n) (v : Fin n) : Slot ℓ → ℝ
  | .probability i => row F g v i
  | .endpoint i => posterior (CandidateNet.fit F g) (Path.degree (data F g z) v) i
  | .selected i => Path.Color.hot (draws F g z v) i
  | .propensity => (data F g z).aux v

theorem output_fits (hn : 0 < n)
    (hη : FitInputs S (fun x => CandidateNet.fit F (g x)))
    (hz : Ω → Words n) (hz' : ∀ v, WordInputs S (fun x => hz x v))
    (v : Fin n) (hk : (fun x => (degree (g x) v:ℝ)) ∈ S)
    (hk' : (fun x => (pathDegree (g x) v:ℝ)) ∈ S) (i : Slot ℓ) :
    Fits S (lookupCost F n) (fun x => output F (g x) (hz x) v i) := by
  let a (x : Key ℓ n) := sample (posterior x.1 x.2.1) (point x.2.2)
  have h := lookup hn hη (k := fun x => degree (g x) v) hk
    (fun x => degree_le (g x) v) (hz' v)
  cases i with
  | probability i => exact h (fun x => posterior x.1 x.2.1 i)
  | selected i => exact h (fun x => Path.Color.hot (a x) i)
  | propensity => exact h (fun x => x.1.2 (a x) / mean x.1)
  | endpoint i =>
    exact lookup hn hη (k := fun x => pathDegree (g x) v) hk'
      (fun x => pathDegree_le (g x) v) (hz' v) (fun x => posterior x.1 x.2.1 i)

/-- Cost of all registers for one graph, including centered entries.
The degree sums are evaluated even for data outside the support. -/
def work (F : Classes ℓ) (n : ℕ) :=
  (n*n^2 + n*(n*5)) + n * Fintype.card (Slot ℓ) * lookupCost F n + n^2*(2*ℓ+5)

variable {w : Ω → Words n}

theorem scalar_centered (hn : 0 < n)
    (hη : FitInputs S (fun x => CandidateNet.fit F (g x)))
    (hg : ∀ e, (fun x => Path.bit (g x e)) ∈ S)
    (hw : ∀ v, (fun x => (data F (g x) (w x)).aux v) ∈ S) (i j : Fin n) :
    Fits S (2*ℓ+5) (fun x => Path.centered (data F (g x) (w x)) i j) := by
  have hd : Fits S (2*ℓ) (fun x => mean (CandidateNet.fit F (g x))) := by
    have hh := Fits.sum_univ
      (fun i x => (CandidateNet.fit F (g x)).1 i * (CandidateNet.fit F (g x)).2 i)
      (fun i => (Fits.input (hη.weight i)).mul (Fits.input (hη.rate i)))
    simpa only [Fintype.card_fin, mean, zero_add, one_add_one_eq_two, Nat.mul_comm ℓ] using hh
  have ha := (Fits.input (hg (i,j))).add (Fits.input (hg (j,i)))
  have hh := ((hd.mul (Fits.input (hw i))).mul (Fits.input (hw j))).div
    (Fits.const S (n:ℝ)) (fun _ => by positivity)
  exact (ha.sub hh).mono (by omega)

/-- Composition after preprocessing. The initial registers are the graph
bits, the arithmetic fit and the posterior word bits. The last registers
include exact endpoint probabilities and the centered edge matrix needed
by the color circuit. The program is uniform over these inputs. -/
theorem program (hn : 0 < n)
    (hη : FitInputs S (fun x => CandidateNet.fit F (g x)))
    (hg : ∀ e, (fun x => Path.bit (g x e)) ∈ S) (hw : ∀ v, WordInputs S (fun x => w x v)) :
    ∃ T, Run S (work F n) 0 T ∧ S ⊆ T ∧
      (∀ v, (fun x => (degree (g x) v:ℝ)) ∈ T) ∧
      (∀ v i, (fun x => output F (g x) (w x) v i) ∈ T) ∧
      (∀ i j, (fun x => Path.centered (data F (g x) (w x)) i j) ∈ T) := by
  have hd := FitsAll.of_fits (fun v x => (degree (g x) v:ℝ)) (degree_fits hg)
  have hp := FitsAll.of_fits (fun v x => (pathDegree (g x) v:ℝ)) (pathDegree_fits hg)
  rw [Fintype.card_fin] at hd hp
  obtain ⟨T,hT,ht⟩ := hd
  obtain ⟨U,hU,htu,hu⟩ := hT.extendAll hp hT.inputs
  have hη' : FitInputs U (fun x => CandidateNet.fit F (g x)) :=
    ⟨fun i => hU.inputs (hη.weight i),fun i => hU.inputs (hη.rate i)⟩
  have hh := FitsAll.of_fits
    (fun a : Fin n × Slot ℓ => fun x => output F (g x) (w x) a.1 a.2)
    (fun a => output_fits hn hη' w (fun v i => hU.inputs (hw v i)) a.1
      (htu (ht a.1)) (hu a.1) a.2)
  rw [Fintype.card_prod, Fintype.card_fin] at hh
  obtain ⟨V,hV,huv,hv⟩ := hU.extendAll hh (Set.Subset.refl _)
  have hη'' : FitInputs V (fun x => CandidateNet.fit F (g x)) :=
    ⟨fun i => hV.inputs (hη.weight i),fun i => hV.inputs (hη.rate i)⟩
  have hh' := FitsAll.of_fits
    (fun a : Fin n × Fin n => fun x => Path.centered (data F (g x) (w x)) a.1 a.2)
    (fun a => scalar_centered hn hη'' (fun e => hV.inputs (hg e))
      (fun i => hv (i,Slot.propensity)) a.1 a.2)
  rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hh'
  obtain ⟨W,hW,hvw,hc⟩ := hV.extendAll hh' (Set.Subset.refl _)
  exact ⟨W,hW,hW.inputs,fun i => hvw (huv (htu (ht i))),fun i j => hvw (hv (i,j)),
    fun i j => hc (i,j)⟩

def exponent (ℓ : ℕ) := 1 + (2*ℓ-1+5) + (2*ℓ-1+5)

def coefficient (F : Classes ℓ) :=
  6 + Fintype.card (Slot ℓ) * (8 * gridCoeff F) * (8 * gridCoeff F * 3 + 2) + (2*ℓ+5)

omit [NeZero ℓ] in
theorem keyCount_bound (F : Classes ℓ) (n : ℕ) :
    keyCount F n ≤ 8 * gridCoeff F * (n+1)^(2*ℓ-1+5) := by
  have hp (k : ℕ) : n^k + 1 ≤ 2*(n+1)^k := by
    have h := Nat.pow_le_pow_left (show n ≤ n+1 by omega) k
    have := Nat.one_le_pow k (n+1) (by omega)
    omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left (gridCoeff F)
    (Nat.pow_le_pow_left (show n ≤ n+1 by omega) (2*ℓ-1)))
    (Nat.mul_le_mul (hp 2) (Nat.mul_le_mul_left 2 (hp 3)))).trans_eq ?_
  rw [pow_add]
  ring

omit [NeZero ℓ] in
theorem work_bound (F : Classes ℓ) (n : ℕ) : work F n ≤ coefficient F * (n+1)^exponent ℓ := by
  let p := 2*ℓ-1+5
  let C := 8 * gridCoeff F
  let B := (n+1)^exponent ℓ
  have hu : keyCount F n ≤ C * (n+1)^p := keyCount_bound _ _
  have hv : keyCount F n *3 + 2 ≤ (C*3+2)*(n+1)^p := by
    have hp := Nat.one_le_pow p (n+1) (by omega)
    nlinarith only [hu,hp]
  have hl : n * Fintype.card (Slot ℓ) * lookupCost F n ≤
      Fintype.card (Slot ℓ) * C * (C*3+2) * B := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right (Fintype.card (Slot ℓ)) (show n ≤ n+1 by omega))
      (Nat.mul_le_mul hu hv)).trans_eq ?_
    rw [show B = (n+1)^1*(n+1)^p*(n+1)^p by rw [← pow_add, ← pow_add]; rfl]
    ring
  have h (k : ℕ) (hk : k ≤ 3) : n^k ≤ B :=
    (Nat.pow_le_pow_left (show n ≤ n+1 by omega) k).trans
      (Nat.pow_le_pow_right (by omega) (by unfold exponent; omega))
  have hr : n*n^2 + n*(n*5) ≤ 6*B := by
    nlinarith only [h 3 le_rfl,h 2 (by decide)]
  have hr' := Nat.mul_le_mul_right (2*ℓ+5) (h 2 (by decide))
  exact (add_le_add (add_le_add hr hl) hr').trans_eq (by
    change _ = (6 + Fintype.card (Slot ℓ) * C * (C*3+2) + (2*ℓ+5)) * B
    ring)

/-- The whole family of posterior draws uses only m n independent words.
All candidate matrices on a replicate can share these registers. -/
theorem program_all (hn : 0 < n) {G : Ω → Fin m → Graph n} {Z : Ω → Bits m n}
    (hη : ∀ r, FitInputs S (fun x => CandidateNet.fit F (G x r)))
    (hg : ∀ r e, (fun x => Path.bit (G x r e)) ∈ S)
    (hz : ∀ r v, WordInputs S (fun x => Z x r v)) :
    ∃ T, Run S (m * work F n) 0 T ∧ S ⊆ T ∧
      ∀ r, (∀ v, (fun x => (degree (G x r) v:ℝ)) ∈ T) ∧
        (∀ v i, (fun x => output F (G x r) (Z x r) v i) ∈ T) ∧
        (∀ i j, (fun x => Path.centered (data F (G x r) (Z x r)) i j) ∈ T) := by
  let contains (T : Set (Ω → ℝ)) (r : Fin m) :=
    (∀ v, (fun x => (degree (G x r) v:ℝ)) ∈ T) ∧
      (∀ v i, (fun x => output F (G x r) (Z x r) v i) ∈ T) ∧
      (∀ i j, (fun x => Path.centered (data F (G x r) (Z x r)) i j) ∈ T)
  have mono {T U : Set (Ω → ℝ)} {r : Fin m} (h : T ⊆ U) (hc : contains T r) :
      contains U r := ⟨fun v => h (hc.1 v), fun v i => h (hc.2.1 v i),
      fun i j => h (hc.2.2 i j)⟩
  have hall (s : Finset (Fin m)) :
      ∃ T, Run S (s.card * work F n) 0 T ∧ ∀ r ∈ s, contains T r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,by rw [card_empty,zero_mul]; exact .nil, by simp⟩
    | @insert r s hr ih =>
      obtain ⟨T,hT,ht⟩ := ih
      obtain ⟨U,hU,_,hu⟩ := program hn (hη r) (hg r) (hz r)
      obtain ⟨W,hW,htw,huw⟩ := hT.append hU hT.inputs
      rw [card_insert_of_notMem hr, Nat.succ_mul]
      refine ⟨W,hW,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact mono huw hu
      · exact mono htw (ht j hj)
  obtain ⟨T,hT,ht⟩ := hall univ
  rw [card_univ, Fintype.card_fin] at hT
  exact ⟨T,hT,hT.inputs,fun r => ht r (mem_univ _)⟩

omit [NeZero ℓ] in
theorem total_bound (F : Classes ℓ) (m n : ℕ) :
    m * work F n + bitCount m n ≤ m * (coefficient F + 1) * (n+1)^exponent ℓ := by
  have h : n^4 ≤ (n+1)^exponent ℓ :=
    (Nat.pow_le_pow_left (show n ≤ n+1 by omega) 4).trans
      (Nat.pow_le_pow_right (by omega) (by unfold exponent; omega))
  exact (add_le_add (Nat.mul_le_mul_left m (work_bound F n))
    ((bitCount_le m n).trans (Nat.mul_le_mul_left m h))).trans_eq (by ring)

end GraphClustering.GraphSample.BitPosterior
end
