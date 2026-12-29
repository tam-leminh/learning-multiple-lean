module

public import PathColorUniform

/-! Explicit binary encodings for color rejection and posterior sampling. -/

@[expose] public section
namespace GraphClustering.Path.Color

theorem width_exists (j : ℕ) : ∃ b : ℕ, j+1 ≤ 2^b := ⟨j, Nat.lt_two_pow_self⟩

def width (j : ℕ) := Nat.find (width_exists j)

theorem width_le (j : ℕ) : width j ≤ j :=
  Nat.find_min' (width_exists j) Nat.lt_two_pow_self

theorem width_spec (j : ℕ) : j+1 ≤ 2^width j := Nat.find_spec (width_exists j)

/-- Number of words with no corresponding color. -/
def extra (j : ℕ) := 2^width j - (j+1)

theorem extra_le (j : ℕ) : extra j ≤ j+1 := by
  have hp : 2^width j ≤ 2*(j+1) := by
    cases h : width j with
    | zero => simp; omega
    | succ m =>
      have hm : ¬j+1 ≤ 2^m := Nat.find_min (width_exists j) (show m < width j by omega)
      rw [pow_succ]
      omega
  unfold extra
  omega

abbrev Word (j : ℕ) := Fin (width j) → Bool
abbrev Trial (j T : ℕ) := Fin T → Word j
abbrev Bits (n L R T : ℕ) := (k : Fin L) → Fin R → Fin n → Trial (k.val+1) T

end GraphClustering.Path.Color

namespace GraphClustering.UniformBits
variable {j k n m L R T : ℕ}

/-- The least width admitting j+1 values, by incremental doubling. -/
def width : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let k := width j
    if j+2 ≤ 2^k then k else k+1

theorem width_eq (j : ℕ) : width j = Path.Color.width j := by
  induction j with
  | zero =>
    exact (Nat.eq_zero_of_le_zero (Path.Color.width_le 0)).symm
  | succ j ih =>
    have hl : Path.Color.width j ≤ Path.Color.width (j+1) :=
      Nat.find_min' (Path.Color.width_exists j) ((Nat.le_succ _).trans (Path.Color.width_spec _))
    rw [width,ih]
    dsimp only
    split
    next h => exact Nat.le_antisymm hl (Nat.find_min' _ h)
    next h =>
      have hh : j+2 ≤ 2^(Path.Color.width j+1) := by
        rw [pow_succ]
        have := Path.Color.width_spec j
        omega
      refine Nat.le_antisymm ?_ (Nat.find_min' _ hh)
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hl (fun he => h (he.symm ▸ Path.Color.width_spec _)))

theorem width_le (j : ℕ) : width j ≤ j := (width_eq j).le.trans (Path.Color.width_le j)

def read : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k+1, z => (z 0).toNat + 2 * read (k := k) (Fin.tail z)

def digits : (k : ℕ) → ℕ → Fin k → Bool
  | 0, _ => Fin.elim0
  | k+1, x => Fin.cons (x % 2 == 1) (digits k (x/2))

theorem read_lt (z : Fin k → Bool) : read z < 2^k := by
  induction k with
  | zero => simp [read]
  | succ k ih =>
    have := ih (Fin.tail z)
    rw [read,pow_succ]
    cases z 0 <;> simp [Bool.toNat] <;> omega

theorem read_digits (k : ℕ) (x : ℕ) (hx : x < 2^k) :
    read (digits k x) = x := by
  induction k generalizing x with
  | zero => simp [read]; simp at hx; omega
  | succ k ih =>
    rw [pow_succ] at hx
    simp only [digits,read,Fin.cons_zero,Fin.tail_cons,ih _ (by omega : x/2 < 2^k)]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h <;> rw [h] <;> norm_num <;> omega

theorem digits_read (z : Fin k → Bool) : digits k (read z) = z := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    rw [digits,read]
    have ha : (((z 0).toNat + 2 * read (Fin.tail z))%2 == 1) = z 0 := by
      cases z 0 <;> simp [Bool.toNat,Nat.add_mod]
    have hb : ((z 0).toNat + 2 * read (Fin.tail z))/2 = read (Fin.tail z) := by
      cases z 0 <;> simp [Bool.toNat]
      omega
    rw [ha,hb,ih]
    exact Fin.cons_self_tail _

def binary (k : ℕ) : (Fin k → Bool) ≃ Fin (2^k) where
  toFun z := ⟨read z,read_lt z⟩
  invFun i := digits k i
  left_inv z := digits_read z
  right_inv i := Fin.ext (read_digits k i i.isLt)

def readWord (j : ℕ) (z : Path.Color.Word j) : ℕ :=
  read (k := width j) (fun i => z (Fin.cast (width_eq j) i))

def writeWord (j x : ℕ) : Path.Color.Word j :=
  fun i => digits (width j) x (Fin.cast (width_eq j).symm i)

theorem readWord_eq (j : ℕ) (z : Path.Color.Word j) : readWord j z = read z := by
  have h {a b : ℕ} (e : a = b) (w : Fin b → Bool) : read (fun i => w (Fin.cast e i)) = read w := by subst a; rfl
  exact h (width_eq j) z

theorem writeWord_eq (j x : ℕ) : writeWord j x = digits (Path.Color.width j) x := by
  have h {a b : ℕ} (e : a = b) : (fun i => digits a x (Fin.cast e.symm i)) = digits b x := by subst a; rfl
  exact h (width_eq j)

def split (j x : ℕ) (hx : x < 2^Path.Color.width j) :
    Fin (j+1) ⊕ Fin (Path.Color.extra j) :=
  if h : x < j+1 then .inl ⟨x,h⟩ else
    .inr ⟨x-(j+1),by unfold Path.Color.extra; omega⟩

def join (j : ℕ) : Fin (j+1) ⊕ Fin (Path.Color.extra j) → ℕ
  | .inl i => i
  | .inr i => j+1+i

theorem join_lt (j : ℕ) (i : Fin (j+1) ⊕ Fin (Path.Color.extra j)) :
    join j i < 2^Path.Color.width j := by
  cases i with
  | inl i => exact i.isLt.trans_le (Path.Color.width_spec j)
  | inr i =>
    have := i.isLt
    unfold Path.Color.extra at this
    rw [join]; omega

theorem split_join (j : ℕ) (i : Fin (j+1) ⊕ Fin (Path.Color.extra j)) :
    split j (join j i) (join_lt j i) = i := by
  cases i with
  | inl i => simp [split,join]; omega
  | inr i => simp [split,join]; omega

theorem join_split (j x : ℕ) (hx : x < 2^Path.Color.width j) : join j (split j x hx) = x := by
  unfold split
  split <;> simp [join]
  omega

def wordCode (j : ℕ) : Path.Color.Word j ≃ Fin (j+1) ⊕ Fin (Path.Color.extra j) where
  toFun z := split j (readWord j z) (by rw [readWord_eq]; exact read_lt z)
  invFun i := writeWord j (join j i)
  left_inv z := by simp only [join_split,writeWord_eq,readWord_eq,digits_read]
  right_inv i := by
    have h : readWord j (writeWord j (join j i)) = join j i := by
      rw [readWord_eq,writeWord_eq,read_digits _ _ (join_lt j i)]
    simp only [h,split_join]

def indexOfSize (n N : ℕ) (h : N = 2 ^ Path.Color.width (n^3)) : Path.Color.Word (n^3) ≃ Fin N where
  toFun z := ⟨readWord (n^3) z,by rw [readWord_eq,h]; exact read_lt z⟩
  invFun i := writeWord (n^3) i
  left_inv z := by simp only [writeWord_eq,readWord_eq,digits_read]
  right_inv i := Fin.ext (by
    change readWord (n^3) (writeWord (n^3) i) = i.val
    rw [readWord_eq,writeWord_eq,read_digits _ _ (by rw [← h]; exact i.isLt)])

end GraphClustering.UniformBits
