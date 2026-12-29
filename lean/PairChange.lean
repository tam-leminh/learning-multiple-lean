module

public import PairSmooth

/-! Change of weights for a common uniform permutation of labelled endpoints. -/

@[expose] public section
noncomputable section
open Finset Fintype Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {C I J : Type} [Fintype C] [Fintype I] [Fintype J]
variable {l m : ℕ} {N : State C} {d Z : ℝ}


def adjusted (a v : C → ℝ) (A : C × C → ℝ) (j : C × C) :=
  iid a j * (A j / iid v j)

def normalizer (a v : C → ℝ) (A : C × C → ℝ) := ∑ j, adjusted a v A j

def tilted (a v : C → ℝ) (A : C × C → ℝ) (j : C × C) :=
  adjusted a v A j / normalizer a v A

theorem tilting {a v : C → ℝ} {A : C × C → ℝ} {b B : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hh : ∑ i, a i = 1)
    (hb : 0 < b) (hB : b ≤ B) (hr : ∀ j, b ≤ A j / iid v j ∧ A j / iid v j ≤ B) :
    0 < normalizer a v A ∧ Pairs a (tilted a v A) (b/B) := by
  have hi : ∑ j, iid a j = 1 := by
    simp only [Fintype.sum_prod_type,iid,← mul_sum,hh,mul_one]
  have hp (j : C × C) : 0 ≤ iid a j := mul_nonneg (ha _) (ha _)
  have hl : b ≤ normalizer a v A := by
    simpa only [normalizer,adjusted,← sum_mul,hi,one_mul] using
      sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (hr j).1 (hp j))
  have hu : normalizer a v A ≤ B := by
    simpa only [normalizer,adjusted,← sum_mul,hi,one_mul] using
      sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (hr j).2 (hp j))
  have hz := hb.trans_le hl
  have hB' := hb.trans_le hB
  refine ⟨hz,?_,?_,by positivity,(div_le_one hB').mpr hB⟩
  · unfold tilted
    rw [← sum_div]
    exact div_self hz.ne'
  · intro j
    rw [tilted,adjusted,div_mul_eq_mul_div,mul_comm b]
    exact div_le_div₀ (mul_nonneg (hp j) (hb.le.trans (hr j).1))
      (mul_le_mul_of_nonneg_left (hr j).1 (hp j)) hz hu

theorem tilt_mass (a v : C → ℝ) (A : C × C → ℝ) (f : Slot m → C) :
    pairMass (tilted a v A) f =
      ((∏ c, a c ^ hist f c) * (pairMass A f / (∏ c, v c ^ hist f c))) /
        normalizer a v A ^ m := by
  rw [← iid_mass,← iid_mass]
  simp only [pairMass,tilted,adjusted,prod_div_distrib,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin]

theorem emp_mass_pos (hl : 0 < l) (N : State C) : 0 < ∏ c, emp l N c ^ N c := by
  apply prod_pos
  intro i _
  by_cases h : N i = 0
  · simp [h]
  · unfold emp; positivity

def totalMass (m : ℕ) (A : C × C → ℝ) (N : State C) :=
  ∑ f : Slot m → C, if hist f = N then pairMass A f else 0

def undo (m : ℕ) (a v : C → ℝ) (A : C × C → ℝ) (N : State C) :=
  normalizer a v A ^ m * ∏ c, v c ^ N c

theorem change_mass (a v : C → ℝ) (A : C × C → ℝ) (hv : ∀ i, 0 < v i)
    (hz : 0 < normalizer a v A) (m : ℕ) (N : State C) :
    totalMass m (tilted a v A) N * undo m a v A N =
      totalMass m A N * (∏ c, a c ^ N c) := by
  have hp : 0 < ∏ c, v c ^ N c := prod_pos fun i _ => pow_pos (hv i) _
  rw [totalMass,totalMass,sum_mul,sum_mul]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : hist f = N
  · rw [ite_eq_left hf,ite_eq_left hf,tilt_mass,hf,undo]
    field_simp
  · simp [hf]

def permutationMass (m : ℕ) (A : C × C → ℝ) (g : I → C) :=
  ∑ e : Slot m ≃ I, pairMass A (g ∘ e)

theorem permutation_bound (hc : Fintype.card C = 4) (hl : 0 < l)
    (hm : 2*m = l) (hI : Fintype.card I = l) (g : I → C)
    (A : C × C → ℝ) {v : C → ℝ} (hv : ∀ i, 0 < v i)
    (hz : 0 < normalizer (emp l (hist g)) v A)
    (hP : Pairs (emp l (hist g)) (tilted (emp l (hist g)) v A) d) :
    permutationMass m A g ≤ (l.factorial:ℝ) * (12/d)^3 * undo m (emp l (hist g)) v A (hist g) := by
  let N := hist g
  let a := emp l N
  let U := undo m a v A N
  have hu : 0 < U := mul_pos (pow_pos hz _) (prod_pos fun i _ => pow_pos (hv i) _)
  have hh : ∑ i, N i = l := (hist_sum g).trans hI
  have hp := pair_bound hc hl hh hP hm
  change totalMass m (tilted a v A) N ≤ (12/d)^3*atom a l N at hp
  have he := mul_le_mul_of_nonneg_right hp hu.le
  unfold U at he
  rw [change_mass a v A hv hz,atom] at he
  have h₀ : (0:ℝ) < ways N := by exact_mod_cast ways_pos _
  have hx : permutationMass m A g = totalMass m A N * ways N := by
    unfold permutationMass totalMass N
    refine Eq.trans ?_ ((shuffle g (fun f : Slot m → C => pairMass A f)).trans ?_)
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext; simp
    · apply congrArg (· * (ways (hist g):ℝ))
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext; simp
  rw [hx]
  apply le_of_mul_le_mul_right _ (emp_mass_pos hl N)
  change totalMass m A N * (ways N:ℝ) * (∏ c, a c ^ N c) ≤
    l.factorial * (12/d)^3 * undo m a v A N * (∏ c, a c ^ N c)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right he h₀.le).trans_eq ?_
  field_simp

end GraphClustering.PairCount
end
