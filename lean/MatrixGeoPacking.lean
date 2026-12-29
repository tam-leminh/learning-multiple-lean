module

public import MatrixGeoCoordinates

/-! A uniform local packing estimate in the mean-one plane. A fixed strength restricts
the plane to a circle. Four sectors suffice for all radii, including radius zero. -/

@[expose] public section
noncomputable section
open Finset Real GraphClustering.Three
open scoped Classical
namespace GraphClustering.MatrixGeo

variable {a b c : Law} {known : Bool} {v s R : ℝ} {S : Finset Law}

/-- Separation is measured in the original variance vectors. -/
structure Packing (known : Bool) (v s : ℝ) (S : Finset Law) : Prop where
  admissible : ∀ a ∈ S, Admissible known v a
  separated : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s ≤ mag (a.q - b.q)

theorem Packing.subset (h : Packing known v s S) {T : Finset Law} (ht : T ⊆ S) :
    Packing known v s T :=
  ⟨fun a ha => h.admissible a (ht ha),
    fun a ha b hb => h.separated a (ht ha) b (ht hb)⟩

theorem Packing.eq_of_close (h : Packing known v s S) (ha : a ∈ S) (hb : b ∈ S)
    (hx : |a.target - b.target| < s) (hy : |vertical a - vertical b| < s) : a = b := by
  by_contra hne
  have hs := (abs_nonneg _).trans_lt hx
  have h1 := (sq_lt_sq₀ (abs_nonneg _) hs.le).mpr hx
  have h2 := (sq_lt_sq₀ (abs_nonneg _) hs.le).mpr hy
  rw [sq_abs] at h1 h2
  have h3 := (sq_le_sq₀ hs.le (mag_nonneg _)).mpr (h.separated a ha b hb hne)
  linarith [plane_distance a b, sq_nonneg s]

theorem ball_diameter {x y z : Triple} (h : mag (x - z) ≤ R)
    (h' : mag (y - z) ≤ R) : mag (x - y) ≤ 2 * R := by
  have hr := (mag_nonneg _).trans h
  have hh := (sq_le_sq₀ (mag_nonneg _) hr).mpr h
  have hh' := (sq_le_sq₀ (mag_nonneg _) hr).mpr h'
  refine (sq_le_sq₀ (mag_nonneg _) (by positivity : 0 ≤ 2 * R)).mp ?_
  have ht : ∑ i, (x - y) i ^ 2 ≤
      ∑ i, (2 * (x - z) i ^ 2 + 2 * (y - z) i ^ 2) := by
    refine sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (x i + y i - 2 * z i)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  rw [mag_sq, dot_sq] at hh hh' ⊢
  linarith

def bins (s R : ℝ) : ℕ := ⌊96 * (R/s)⌋₊ + 1

def bin (s R t : ℝ) : ℕ := ⌊(t + 48 * R)/s⌋₊

theorem bins_le (hs : 0 < s) (hr : s ≤ R) :
    (bins s R : ℝ) ≤ 97 * (R/s) := by
  have hu : 1 ≤ R/s := (one_le_div hs).mpr hr
  unfold bins
  rw [Nat.cast_add, Nat.cast_one]
  have h := Nat.floor_le (show (0 : ℝ) ≤ 96 * (R/s) by linarith)
  linarith

theorem bin_mem (hs : 0 < s) {t : ℝ} (ht : |t| ≤ 48 * R) :
    bin s R t ∈ range (bins s R) := by
  apply mem_range.mpr
  refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [le_abs_self t]) hs.le

theorem bin_close (hs : 0 < s) {t u : ℝ} (ht : |t| ≤ 48 * R) (hu : |u| ≤ 48 * R)
    (he : bin s R t = bin s R u) : |t - u| < s := by
  have h (x y : ℝ) (hy : |y| ≤ 48 * R) (hxy : bin s R x = bin s R y) : x - y < s := by
    have hm := Nat.lt_floor_add_one ((x + 48 * R)/s)
    unfold bin at hxy
    rw [hxy] at hm
    have hh := Nat.floor_le (show 0 ≤ (y + 48 * R)/s from
      div_nonneg (by linarith [(abs_le.mp hy).1]) hs.le)
    have hu' : (x - y)/s < 1 := by
      rw [show (x - y)/s = (x + 48 * R)/s - (y + 48 * R)/s by ring]
      linarith
    exact (div_lt_one hs).mp hu'
  exact abs_sub_lt_iff.mpr ⟨h t u hu he, h u t ht he.symm⟩

theorem coordinate_window (h : gap a c ≤ 2 * R) :
    |a.target - c.target| ≤ 48 * R ∧ |vertical a - vertical c| ≤ 48 * R := by
  constructor
  · linarith [target_lipschitz a c]
  · linarith [vertical_lipschitz a c]

theorem same_side_slope {x y u w : ℝ} (h : x^2 + u^2 = y^2 + w^2)
    (hx : |x| ≤ |u|) (hy : |y| ≤ |w|) (hs : 0 ≤ u ↔ 0 ≤ w) :
    |u - w| ≤ |x - y| := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu] at hx
    rw [abs_of_nonneg (hs.mp hu)] at hy
    exact sector_slope h hx hy
  rw [abs_of_neg (lt_of_not_ge hu)] at hx
  rw [abs_of_neg (lt_of_not_ge (mt hs.mpr hu))] at hy
  have he := sector_slope (by simpa only [neg_sq] using h) hx hy
  rwa [neg_sub_neg, abs_sub_comm w u] at he

def sector (a : Law) : Bool × Bool :=
  if |a.target| ≤ |vertical a| then (true, decide (0 ≤ vertical a))
  else (false, decide (0 ≤ a.target))

def projected (c a : Law) : ℝ :=
  if |a.target| ≤ |vertical a| then a.target - c.target else vertical a - vertical c

theorem projected_le (h : gap a c ≤ 2 * R) : |projected c a| ≤ 48 * R := by
  unfold projected
  split
  · exact (coordinate_window h).1
  · exact (coordinate_window h).2

theorem sector_close (hν : a.ν = b.ν) (he : sector a = sector b)
    (hp : |projected c a - projected c b| < s) :
    |a.target - b.target| < s ∧ |vertical a - vertical b| < s := by
  by_cases ha : |a.target| ≤ |vertical a| <;>
    by_cases hb : |b.target| ≤ |vertical b| <;>
    simp [projected, sector, ha, hb] at he hp
  · exact ⟨hp, (same_side_slope (circle hν) ha hb he).trans_lt hp⟩
  · have h : vertical a ^ 2 + a.target ^ 2 = vertical b ^ 2 + b.target ^ 2 := by
      linarith [circle hν]
    exact ⟨(same_side_slope h (le_of_not_ge ha) (le_of_not_ge hb) he).trans_lt hp, hp⟩

theorem Packing.circle_count (h : Packing true v s S) (hs : 0 < s)
    (hw : ∀ a ∈ S, gap a c ≤ 2 * R) :
    S.card ≤ 4 * bins s R := by
  let code (a : Law) := (sector a, bin s R (projected c a))
  let codes := (univ : Finset (Bool × Bool)) ×ˢ range (bins s R)
  have hb : codes.card = 4 * bins s R := by
    simp [codes, Fintype.card_prod]
  rw [← hb]
  refine card_le_card_of_injOn code ?_ ?_
  · intro a ha
    exact mem_product.mpr ⟨mem_univ _, bin_mem hs (projected_le (hw a ha))⟩
  intro a ha b hb he
  obtain ⟨hsector, hbin⟩ := Prod.mk.inj he
  have hν := (h.admissible a ha rfl).trans (h.admissible b hb rfl).symm
  have hnear := bin_close hs (projected_le (hw a ha)) (projected_le (hw b hb)) hbin
  exact h.eq_of_close ha hb (sector_close hν hsector hnear).1 (sector_close hν hsector hnear).2

theorem Packing.plane_count (h : Packing known v s S) (hs : 0 < s)
    (hw : ∀ a ∈ S, gap a c ≤ 2 * R) :
    S.card ≤ bins s R ^ 2 := by
  let code (a : Law) :=
    (bin s R (a.target - c.target), bin s R (vertical a - vertical c))
  let codes := range (bins s R) ×ˢ range (bins s R)
  have hb : codes.card = bins s R ^ 2 := by simp [codes, sq]
  rw [← hb]
  refine card_le_card_of_injOn code ?_ ?_
  · intro a ha
    have hh := coordinate_window (hw a ha)
    exact mem_product.mpr ⟨bin_mem hs hh.1, bin_mem hs hh.2⟩
  intro a ha b hb he
  have h1 := coordinate_window (hw a ha)
  have h2 := coordinate_window (hw b hb)
  obtain ⟨hx, hy⟩ := Prod.mk.inj he
  apply h.eq_of_close ha hb
  · simpa using bin_close hs h1.1 h2.1 hx
  · simpa using bin_close hs h1.2 h2.2 hy

theorem Packing.local_bound (h : Packing known v s S) (hs : 0 < s) (hr : s ≤ R)
    (hd : ∀ a ∈ S, ∀ b ∈ S, gap a b ≤ 2 * R) :
    (S.card : ℝ) ≤ 10000 * (R / s) ^ dimension known := by
  have hR := hs.trans_le hr
  rcases S.eq_empty_or_nonempty with e | ⟨c,hc⟩
  · rw [e, card_empty, Nat.cast_zero]
    positivity
  have hwin (a : Law) (ha : a ∈ S) := hd a ha c hc
  cases known
  · have hh : (S.card : ℝ) ≤ (bins s R : ℝ)^2 := by exact_mod_cast h.plane_count hs hwin
    refine hh.trans ((pow_le_pow_left₀ (by positivity) (bins_le hs hr) 2).trans ?_)
    change (97 * (R/s))^2 ≤ 10000 * (R/s)^2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  · have hh : (S.card : ℝ) ≤ 4 * (bins s R : ℝ) := by exact_mod_cast h.circle_count hs hwin
    change (S.card : ℝ) ≤ 10000 * (R/s)^1
    rw [pow_one]
    linarith [bins_le hs hr, div_pos hR hs]

theorem Packing.profile_ball (h : Packing known v s S) (hs : 0 < s) (hr : s ≤ R)
    (y : Triple) :
    ((S.filter fun a => mag (a.f - y) ≤ R).card : ℝ) ≤
      10000 * (R / s) ^ dimension known := by
  apply (h.subset (filter_subset _ _)).local_bound hs hr
  exact fun _ ha _ hb => ball_diameter (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem Packing.variance_ball (h : Packing known v s S) (hs : 0 < s) (hr : s ≤ R)
    (y : Triple) :
    ((S.filter fun a => mag (a.q - y) ≤ R).card : ℝ) ≤
      10000 * (R / s) ^ dimension known := by
  apply (h.subset (filter_subset _ _)).local_bound hs hr
  exact fun a ha b hb =>
    (profile_lipschitz a b).trans (ball_diameter (mem_filter.mp ha).2 (mem_filter.mp hb).2)

theorem Packing.card_le (h : Packing known v s S) (hs : 0 < s) :
    (S.card : ℝ) ≤ 10000 * (max 1 s / s) ^ dimension known := by
  refine h.local_bound hs (le_max_right _ _) ?_
  intro a _ b _
  have hm (x : Law) : mag (x.f - 0) ≤ max 1 s := by
    rw [sub_zero, mag, x.normed, Real.sqrt_one]
    exact le_max_left _ _
  exact ball_diameter (hm a) (hm b)

end GraphClustering.MatrixGeo
end
