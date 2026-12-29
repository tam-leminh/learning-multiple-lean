module

public import UniformDyadicBase
public import TrialCostVector

/-! Uniform arithmetic instructions on named registers. Inversion and square
root agree with the total real operations, including at zero. Every denominator
is positive even in an arm that a branch would skip. -/

@[expose] public section
namespace GraphClustering.UniformVec

open NetEval UniformDyadic
variable {ι : Type} {ρ : ι → ℝ} {a b c d n p : ℕ} {x y z w : ℝ} {f g h j : Expr ι}

structure S (ρ : ι → ℝ) (f : Expr ι) (a : ℕ) (x : ℝ) : Prop where
  value : f.eval ρ = x
  safe : f.safe ρ
  ops : f.ops ≤ a

abbrev V (ι : Type) (n : ℕ) := Fin n → Expr ι
abbrev M (ι : Type) (n p : ℕ) := Fin n → Fin p → Expr ι

def Vec (ρ : ι → ℝ) (f : V ι n) (a : ℕ) (u : Probe.E n) : Prop :=
  ∀ i, S ρ (f i) a (u i)

def Mat (ρ : ι → ℝ) (f : M ι n p) (a : ℕ) (H : Probe.Rect n p) : Prop :=
  ∀ i j, S ρ (f i j) a (H (TrialCost.e j) i)

def constNat (ι : Type) (k : ℕ) : Expr ι := natExpr k

def pos (f : Expr ι) : Expr ι := .branch f .zero .one f

def inv (f : Expr ι) : Expr ι :=
  .branch f .zero
    (.branch .zero f .zero (.sub .zero (.div .one (pos (.sub .zero f)))))
    (.div .one (pos f))

def root (f : Expr ι) : Expr ι := .sqrt (.branch f .zero .zero f)

def quot (f g : Expr ι) : Expr ι := .mul f (inv g)

def invCost (a : ℕ) := 6*a+21
def rootCost (a : ℕ) := 2*a+4
def dot (n a b : ℕ) := n*(a+b+2)+1
def coordCost (n a : ℕ) := rootCost (dot n a a) + 1 + a + 1
def selectCost (n a b : ℕ) := rootCost (dot n a a) + 1 + (n * coordCost n b + 1) + a + 1
def unitCost (n a : ℕ) := invCost (rootCost (dot n a a)) + a + 1
def normCost (n a b : ℕ) := unitCost n (selectCost n a b)

theorem S.mono (hf : S ρ f a x) (h : a ≤ b) : S ρ f b x :=
  ⟨hf.value,hf.safe,hf.ops.trans h⟩

theorem S.congr (hf : S ρ f a x) (h : x = y) : S ρ f a y :=
  ⟨hf.value.trans h,hf.safe,hf.ops⟩

theorem S.var (ρ : ι → ℝ) (i : ι) : S ρ (.var i) 1 (ρ i) := ⟨rfl,trivial,le_rfl⟩
theorem S.zero (ρ : ι → ℝ) : S ρ .zero 1 0 := ⟨rfl,trivial,le_rfl⟩
theorem S.one (ρ : ι → ℝ) : S ρ .one 1 1 := ⟨rfl,trivial,le_rfl⟩

theorem constNat_ok (ρ : ι → ℝ) (k : ℕ) : S ρ (constNat ι k) (2*k+1) k :=
  ⟨natExpr_eval ρ k,natExpr_safe ρ k,(natExpr_ops k).le⟩

theorem S.add (hf : S ρ f a x) (hg : S ρ g b y) :
    S ρ (.add f g) (a+b+1) (x+y) :=
  ⟨by rw [Expr.eval,hf.value,hg.value],⟨hf.safe,hg.safe⟩,
    Nat.add_le_add_right (Nat.add_le_add hf.ops hg.ops) _⟩

theorem S.sub (hf : S ρ f a x) (hg : S ρ g b y) :
    S ρ (.sub f g) (a+b+1) (x-y) :=
  ⟨by rw [Expr.eval,hf.value,hg.value],⟨hf.safe,hg.safe⟩,
    Nat.add_le_add_right (Nat.add_le_add hf.ops hg.ops) _⟩

theorem S.mul (hf : S ρ f a x) (hg : S ρ g b y) :
    S ρ (.mul f g) (a+b+1) (x*y) :=
  ⟨by rw [Expr.eval,hf.value,hg.value],⟨hf.safe,hg.safe⟩,
    Nat.add_le_add_right (Nat.add_le_add hf.ops hg.ops) _⟩

theorem S.branch (hf : S ρ f a x) (hg : S ρ g b y) (hh : S ρ h c z) (hj : S ρ j d w) :
    S ρ (.branch f g h j) (a+b+c+d+1) (if x ≤ y then z else w) :=
  ⟨by rw [Expr.eval,hf.value,hg.value,hh.value,hj.value],⟨hf.safe,hg.safe,hh.safe,hj.safe⟩,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hf.ops hg.ops)
      hh.ops) hj.ops) _⟩

theorem S.sum {t : V ι n} {u : Fin n → ℝ} (ht : ∀ i, S ρ (t i) a (u i)) :
    S ρ (sumExpr n t) (n*(a+1)+1) (∑ i, u i) :=
  ⟨by rw [sumExpr_eval]; exact Finset.sum_congr rfl (fun i _ => (ht i).value),
    sumExpr_safe (fun i => (ht i).safe),sumExpr_ops (fun i => (ht i).ops)⟩

theorem S.root (hf : S ρ f a x) : S ρ (root f) (rootCost a) (Real.sqrt x) := by
  refine ⟨?_,?_,?_⟩
  · simp only [UniformVec.root,Expr.eval,hf.value]
    split_ifs
    next h => rw [Real.sqrt_eq_zero_of_nonpos h,Real.sqrt_zero]
    next => rfl
  · rw [UniformVec.root,Expr.safe]
    refine ⟨⟨hf.safe,trivial,trivial,hf.safe⟩,?_⟩
    change 0 ≤ if f.eval ρ ≤ 0 then 0 else f.eval ρ
    by_cases h : f.eval ρ ≤ 0
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact (lt_of_not_ge h).le
  · simp only [UniformVec.root,Expr.ops,rootCost]
    have := hf.ops
    omega

theorem S.inv (hf : S ρ f a x) : S ρ (inv f) (invCost a) x⁻¹ := by
  have hp (e : Expr ι) : 0 < (pos e).eval ρ := by
    change 0 < if e.eval ρ ≤ 0 then 1 else e.eval ρ
    by_cases h : e.eval ρ ≤ 0
    · rw [ite_eq_left h]; exact zero_lt_one
    · rw [ite_eq_right h]; exact lt_of_not_ge h
  have hs (e : Expr ι) (he : e.safe ρ) : (pos e).safe ρ :=
    ⟨he,trivial,trivial,he⟩
  refine ⟨?_,?_,?_⟩
  · simp only [UniformVec.inv,pos,Expr.eval,hf.value,zero_sub]
    rcases lt_trichotomy x 0 with hx|hx|hx
    · simp [hx.le,hx.not_ge,not_le.mpr (neg_pos.mpr hx)]
    · simp [hx]
    · simp [hx.not_ge]
  · exact ⟨hf.safe,trivial,⟨trivial,hf.safe,trivial,
      ⟨trivial,⟨trivial,hs _ ⟨trivial,hf.safe⟩,hp _⟩⟩⟩,
      ⟨trivial,hs _ hf.safe,hp _⟩⟩
  · simp only [UniformVec.inv,pos,Expr.ops,invCost]
    have := hf.ops
    omega

theorem S.div (hf : S ρ f a x) (hg : S ρ g b y) :
    S ρ (quot f g) (a+invCost b+1) (x/y) :=
  (hf.mul hg.inv).congr (div_eq_mul_inv _ _).symm

end GraphClustering.UniformVec
