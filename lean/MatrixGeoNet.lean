module

public import MatrixGeoPacking

/-! Deterministic maximum-cardinality packings and the profile lists in Proposition 6.
The construction depends on the strength exactly in the known-strength model. -/

@[expose] public section
noncomputable section
open Finset Real GraphClustering.Three
open scoped Classical
namespace GraphClustering.MatrixGeo

variable {a b : Law} {known : Bool} {v s R : ℝ} {S : Finset Law}

theorem mag_symm (x y : Triple) : mag (x - y) = mag (y - x) := by
  apply (sq_eq_sq₀ (mag_nonneg _) (mag_nonneg _)).mp
  simp only [mag_sq, dot_sq, Pi.sub_apply]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem mag_self (x : Triple) : mag (x - x) = 0 := by simp [mag, dot]

structure MaxPacking (known : Bool) (v s : ℝ) (S : Finset Law) : Prop
    extends Packing known v s S where
  maximum : ∀ T, Packing known v s T → T.card ≤ S.card

theorem exists_max_packing (known : Bool) (v : ℝ) (hs : 0 < s) :
    ∃ S, MaxPacking known v s S := by
  let P (n : ℕ) := ∃ T, Packing known v s T ∧ T.card = n
  let B := ⌊10000 * (max 1 s / s) ^ dimension known⌋₊
  have h0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, card_empty⟩
  obtain ⟨S, hS, hc⟩ := Nat.findGreatest_spec (Nat.zero_le B) h0
  refine ⟨S, hS, ?_⟩
  intro T hT
  rw [hc]
  exact Nat.le_findGreatest (Nat.le_floor (hT.card_le hs)) ⟨T, hT, rfl⟩

theorem MaxPacking.maximal (h : MaxPacking known v s S) {T : Finset Law}
    (ht : S ⊆ T) (hp : Packing known v s T) : S = T :=
  eq_of_subset_of_card_le ht (h.maximum T hp)

theorem MaxPacking.cover (h : MaxPacking known v s S) (hs : 0 < s)
    (ha : Admissible known v a) : ∃ b ∈ S, mag (a.q - b.q) < s := by
  by_contra! hn
  have ht : Packing known v s (insert a S) := by
    constructor
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact ha
      · exact h.admissible _ hb
    intro b hb c hc hbc
    rcases mem_insert.mp hb with rfl | hb' <;> rcases mem_insert.mp hc with rfl | hc'
    · exact (hbc rfl).elim
    · exact hn _ hc'
    · rw [mag_symm]
      exact hn _ hb'
    · exact h.separated _ hb' _ hc' hbc
  have he := h.maximal (subset_insert a S) ht
  have hm : a ∈ S := he.symm ▸ mem_insert_self a S
  exact hs.not_ge ((hn a hm).trans_eq (mag_self _))

def net (known : Bool) (v s : ℝ) : Finset Law :=
  if hs : 0 < s then (exists_max_packing known (if known then v else 0) hs).choose else ∅

theorem net_unknown (v w s : ℝ) : net false v s = net false w s := rfl

theorem net_maximum (known : Bool) (v : ℝ) (hs : 0 < s) :
    MaxPacking known v s (net known v s) := by
  rw [net, dite_eq_left hs]
  cases known
  · have h := (exists_max_packing false 0 hs).choose_spec
    refine ⟨⟨fun _ _ ht => by contradiction, h.separated⟩, ?_⟩
    exact fun T ht => h.maximum T ⟨fun _ _ he => by contradiction, ht.separated⟩
  · exact (exists_max_packing true v hs).choose_spec

theorem net_admissible (ha : a ∈ net known v s) : Admissible known v a := by
  by_cases hs : 0 < s
  · exact (net_maximum known v hs).admissible a ha
  simp [net, hs] at ha

theorem net_cover (hs : 0 < s) (ha : Admissible known v a) :
    ∃ b ∈ net known v s, gap a b < s := by
  obtain ⟨b, hb, h⟩ := (net_maximum known v hs).cover hs ha
  exact ⟨b, hb, (profile_lipschitz a b).trans_lt h⟩

theorem net_separated (hs : 0 < s) (ha : a ∈ net known v s) (hb : b ∈ net known v s)
    (hne : a ≠ b) : s / 12 ≤ gap a b := by
  have h := (net_maximum known v hs).separated a ha b hb hne
  linarith [inverse_lipschitz a b]

theorem net_count (known : Bool) (v : ℝ) (hs : 0 < s) (hr : s ≤ R) (c : Law) :
    (((net known v s).filter fun a => gap c a ≤ R).card : ℝ) ≤
      10000 * (R / s) ^ dimension known := by
  simp_rw [gap_symm c]
  exact (net_maximum known v hs).profile_ball hs hr c.f

theorem net_card (known : Bool) (v : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    ((net known v s).card : ℝ) ≤ 10000 * (1 / s) ^ dimension known := by
  simpa only [max_eq_left hs'] using (net_maximum known v hs).card_le hs

theorem eq_of_gap_zero (h : gap a b = 0) : a = b := by
  have hq : a.q = b.q := by
    funext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [q_profile a b i]))
  have hν : a.ν = b.ν := sub_eq_zero.mp
    (abs_nonpos_iff.mp (by linarith [strength_profile a b]))
  cases a
  cases b
  exact (Law.mk.injEq ..).mpr ⟨hq, hν⟩

theorem profile_injective : Function.Injective Law.f := by
  intro a b h
  exact eq_of_gap_zero (by rw [gap, h, mag_self])

def flat : Law := point 0 0 (by norm_num) (by norm_num)

theorem flat_strength : flat.ν = 1 := by norm_num [flat, point]

theorem strength_one (h : a.ν = 1) : a = flat := by
  have he := circle (h.trans flat_strength.symm)
  have h1 : flat.target = 0 := point_target _ _ _ _
  have h2 : vertical flat = 0 := point_vertical _ _ _ _
  have hh := plane_distance a flat
  rw [h1, h2] at he hh
  rw [sub_zero, sub_zero] at hh
  have hm : mag (a.q - flat.q) = 0 := by nlinarith
  exact eq_of_gap_zero (le_antisymm ((profile_lipschitz _ _).trans hm.le) (gap_nonneg _ _))

theorem net_degenerate (hs : 0 < s) : net true 1 s = {flat} := by
  have h (b : Law) (hb : b ∈ net true 1 s) : b = flat :=
    strength_one (net_admissible hb rfl)
  obtain ⟨b, hb, _⟩ := net_cover (known := true) (v := 1) hs (fun _ => flat_strength)
  ext x
  rw [mem_singleton]
  exact ⟨h x, fun hx => (hx.trans (h b hb).symm).symm ▸ hb⟩

/-- Geometric hypotheses for a deterministic list in Lemma 7(ii).
The center of a counting ball need not be admissible. -/
structure ProfileList (known : Bool) (v s : ℝ) (L : List Law) : Prop where
  nodup : (L.map Law.f).Nodup
  admissible : ∀ a ∈ L, Admissible known v a
  cover : ∀ a, Admissible known v a → ∃ b ∈ L, gap a b < s
  count : ∀ y : Triple, ∀ R : ℝ, s ≤ R →
    (((L.map Law.f).filter fun g => decide (mag (g - y) ≤ R)).length : ℝ) ≤
      10000 * (R / s) ^ dimension known
  target : ∀ a b : Law, |a.target - b.target| ≤ 24 * gap a b
  positive : ∀ a b : Law, 1 / 6 ≤ dot a.f b.f

theorem net_list (known : Bool) (v : ℝ) (hs : 0 < s) :
    ProfileList known v s (net known v s).toList := by
  refine ⟨(nodup_toList _).map profile_injective, ?_, ?_, ?_, target_lipschitz, dot_lower⟩
  · exact fun _ ha => net_admissible (mem_toList.mp ha)
  · intro a ha
    obtain ⟨b, hb, hg⟩ := net_cover hs ha
    exact ⟨b, mem_toList.mpr hb, hg⟩
  intro y R hr
  rw [List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((nodup_toList _).filter _), List.toFinset_filter,
    toList_toFinset]
  simpa only [Function.comp_apply, decide_eq_true_eq] using
    (net_maximum known v hs).profile_ball hs hr y

def spacing (j : ℕ) : ℝ := 1 / 2 ^ j

def candidates (known : Bool) (v : ℝ) (j : ℕ) := (net known v (spacing j)).toList

theorem spacing_pos (j : ℕ) : 0 < spacing j := by unfold spacing; positivity

theorem spacing_le_one (j : ℕ) : spacing j ≤ 1 := by
  rw [spacing, div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

/-- One choice for every strength and every horizon. -/
theorem proposition6_lists (known : Bool) (v : ℝ) (j : ℕ) :
    ProfileList known v (spacing j) (candidates known v j) :=
  net_list known v (spacing_pos j)

theorem candidates_unknown (v w : ℝ) : candidates false v = candidates false w := rfl

theorem candidates_card (known : Bool) (v : ℝ) (j : ℕ) :
    ((candidates known v j).length : ℝ) ≤ 10000 * (2 ^ j) ^ dimension known := by
  rw [candidates, length_toList]
  simpa only [spacing, one_div_one_div] using
    net_card known v (spacing_pos j) (spacing_le_one j)

theorem candidates_cover (ha : Admissible known v a) (j : ℕ) :
    ∃ b ∈ candidates known v j, gap a b < spacing j ∧
      |a.target - b.target| < 24 * spacing j ∧
      1 - spacing j ^ 2 / 2 < dot a.f b.f := by
  obtain ⟨b, hb, hg⟩ := (proposition6_lists known v j).cover a ha
  refine ⟨b, hb, hg, by linarith [target_lipschitz a b], ?_⟩
  rw [dot_gap]
  linarith [(sq_lt_sq₀ (gap_nonneg a b) (spacing_pos j).le).mpr hg]

theorem candidates_count (known : Bool) (v : ℝ) (c : Law) {j h : ℕ} (hh : h ≤ j) :
    (((candidates known v j).filter fun a => decide (gap c a ≤ spacing h)).length : ℝ) ≤
      10000 * ((2:ℝ) ^ (j-h)) ^ dimension known := by
  have hr : spacing j ≤ spacing h :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hh)
  have he : spacing h / spacing j = (2:ℝ) ^ (j-h) := by
    rw [spacing, spacing, div_div_div_comm, div_one, one_div_div,
      pow_sub₀ _ (by norm_num) hh, div_eq_mul_inv]
  rw [candidates, ← List.toFinset_card_of_nodup ((nodup_toList _).filter _),
    List.toFinset_filter, toList_toFinset, ← he]
  simpa only [decide_eq_true_eq] using net_count known v (spacing_pos j) hr c

theorem profile_inverse (a : Law) (i : GroupIndex) :
    a.q i = a.f i / ((∑ k, a.f k) / 3) := by
  have he : (∑ k, a.f k) / 3 = a.ν := by
    simp only [Law.f, ← mul_sum, a.mean]
    ring
  rw [he, Law.f, eq_div_iff a.positive.ne']
  ring

theorem circle_radius (a : Law) :
    mag (a.q - (fun _ => 1)) = √((a.ν)⁻¹ ^ 2 - 1) := by
  have h : mag a.q = a.ν⁻¹ := by
    apply mul_left_cancel₀ a.positive.ne'
    rw [a.calibration, mul_inv_cancel₀ a.positive.ne']
  have he : mag (a.q - (fun _ => 1)) ^ 2 = mag a.q ^ 2 - 1 := by
    rw [mag_sq, dot_sq, mag_sq, dot_sq]
    simp only [Pi.sub_apply, sub_sq, mul_one, one_pow, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, a.mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  rw [← h, ← he, Real.sqrt_sq (mag_nonneg _)]

theorem net_nonempty_iff (known : Bool) (v : ℝ) (hs : 0 < s) :
    (net known v s).Nonempty ↔ ∃ a, Admissible known v a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, net_admissible ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, _⟩ := net_cover hs ha
    exact ⟨b, hb⟩

end GraphClustering.MatrixGeo
end
