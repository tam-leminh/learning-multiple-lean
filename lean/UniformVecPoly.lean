module

public import GraphSweepCost
public import UniformVec

/-! Polynomial operation bounds for the vector instructions. -/

@[expose] public section
namespace GraphClustering.UniformVec

open GraphSweepCost (Poly const)
variable {f g h : ℕ → ℕ → ℕ}

theorem poly_inv (ha : Poly f) : Poly (fun n p => invCost (f n p)) :=
  ((const 6).mul ha).add (const 21)

theorem poly_root (ha : Poly f) : Poly (fun n p => rootCost (f n p)) :=
  ((const 2).mul ha).add (const 4)

theorem poly_dot (hn : Poly f) (ha : Poly g) (hb : Poly h) :
    Poly (fun n p => dot (f n p) (g n p) (h n p)) :=
  (hn.mul ((ha.add hb).add (const 2))).add (const 1)

theorem poly_coord (hn : Poly f) (ha : Poly g) :
    Poly (fun n p => coordCost (f n p) (g n p)) :=
  (((poly_root (poly_dot hn ha ha)).add (const 1)).add ha).add (const 1)

theorem poly_select (hn : Poly f) (ha : Poly g) (hb : Poly h) :
    Poly (fun n p => selectCost (f n p) (g n p) (h n p)) :=
  ((((poly_root (poly_dot hn ha ha)).add (const 1)).add
    ((hn.mul (poly_coord hn hb)).add (const 1))).add ha).add (const 1)

theorem poly_unit (hn : Poly f) (ha : Poly g) :
    Poly (fun n p => unitCost (f n p) (g n p)) :=
  ((poly_inv (poly_root (poly_dot hn ha ha))).add ha).add (const 1)

theorem poly_norm (hn : Poly f) (ha : Poly g) (hb : Poly h) :
    Poly (fun n p => normCost (f n p) (g n p) (h n p)) :=
  poly_unit hn (poly_select hn ha hb)

variable {m n a b c d : ℕ}

theorem dot_mono (hn : m ≤ n) (ha : a ≤ c) (hb : b ≤ d) : dot m a b ≤ dot n c d :=
  Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.add_le_add ha hb) _)) _

theorem rootCost_mono (ha : a ≤ c) : rootCost a ≤ rootCost c := by
  unfold rootCost
  omega

theorem invCost_mono (ha : a ≤ c) : invCost a ≤ invCost c := by
  unfold invCost
  omega

theorem coordCost_mono (hn : m ≤ n) (ha : a ≤ c) : coordCost m a ≤ coordCost n c := by
  have h := rootCost_mono (dot_mono hn ha ha)
  unfold coordCost
  omega

theorem selectCost_mono (hn : m ≤ n) (ha : a ≤ c) (hb : b ≤ d) :
    selectCost m a b ≤ selectCost n c d := by
  have h := rootCost_mono (dot_mono hn ha ha)
  have h' := Nat.mul_le_mul hn (coordCost_mono hn hb)
  unfold selectCost
  omega

theorem unitCost_mono (hn : m ≤ n) (ha : a ≤ c) : unitCost m a ≤ unitCost n c := by
  have h := invCost_mono (rootCost_mono (dot_mono hn ha ha))
  unfold unitCost
  omega

theorem normCost_mono (hn : m ≤ n) (ha : a ≤ c) (hb : b ≤ d) :
    normCost m a b ≤ normCost n c d :=
  unitCost_mono hn (selectCost_mono hn ha hb)

end GraphClustering.UniformVec
