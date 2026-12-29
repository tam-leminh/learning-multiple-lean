module

public import UniformProbeStep
public import UniformVecPoly

/-! The cost of a full run, including the fallback at every normalization.
One round always reads stored directions, so there is no substitution of
earlier round expressions into later rounds. -/

@[expose] public section
namespace GraphClustering.UniformProbe

open UniformVec
open GraphSweepCost (Poly rows cols const)

def roundBudget (n p : ℕ) :=
  n + n*(productCost n p + 1) + n*(turnCost n + 1) +
    p*(advanceCost n p + 1) + (scoreCost n p + 1)

def bodyBudget (n p : ℕ) :=
  n*n + (n+1)*p + n + p*(seedCost p + 1) + n*roundBudget n p

def budget (n p : ℕ) := 80*(n+1)^6 + bodyBudget n p + blockBudget n

theorem round_le {n : ℕ} (p : ℕ) (i : Fin n) : (round p i).work ≤ roundBudget n p := by
  have hs := init_agrees n (0 : Probe.E p)
  have ha := project_ok 0 0 hs i
  have hw := turn_ok 0 0 hs i 0
  have hq := advance_ok 0 0 hs i 0
  have hv := score_ok 0 0 hs i 0
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (rowWork_le (fun j => (ha j).ops)) n)
    (rowWork_le (fun j => (hw j).ops))) (rowWork_le (fun j => (hq j).ops)))
    (Nat.add_le_add_right hv.ops 1)

theorem body_le (n p : ℕ) : (body n p).work ≤ bodyBudget n p := by
  have hu := seed_ok (0 : Probe.E p)
  have hr : (∑ i : Fin n, (round p i).work) ≤ n * roundBudget n p := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => round_le (n := n) p i)
  exact Nat.add_le_add (Nat.add_le_add_left (rowWork_le (fun j => (hu j).ops)) _) hr

theorem round_poly : Poly roundBudget := by
  have h₁ := const 1
  have h₂ := const 2
  have hd := poly_dot rows h₁ h₁
  have he := poly_dot cols h₁ h₁
  have hL := hd.add h₂
  have hn := (h₂.mul rows).add h₁
  have hp := (h₂.mul cols).add h₁
  have hsn := poly_inv (poly_root hn)
  have hsp := poly_inv (poly_root hp)
  have ha := poly_dot rows ((hsn.add he).add h₁) hL
  have hw := poly_norm rows (poly_dot rows hd hL) hL
  have hq := poly_norm cols (poly_dot cols ((hsp.add hd).add h₁) hL) hL
  have hratio := poly_inv (poly_root ((hp.add (poly_inv hn)).add h₁))
  have htr := (rows.mul ((poly_dot rows (poly_dot rows hL h₁) hL).add h₁)).add h₁
  have hv := (hratio.add (((poly_dot rows h₁ hd).add
    ((htr.add (poly_inv hn)).add h₁)).add h₁)).add h₁
  exact (((rows.add (rows.mul (ha.add h₁))).add (rows.mul (hw.add h₁))).add
    (cols.mul (hq.add h₁))).add (hv.add h₁)

theorem body_poly : Poly bodyBudget := by
  have h := const 1
  have hs := poly_norm cols h h
  exact ((((rows.mul rows).add ((rows.add h).mul cols)).add rows).add
    (cols.mul (hs.add h))).add (rows.mul round_poly)

theorem budget_poly : Poly budget := by
  have hc := (const 80).mul ((rows.add (const 1)).pow 6)
  have hb := (rows.mul ((rows.mul (const 2)).add (const 3))).add (const 1)
  exact (hc.add body_poly).add hb

end GraphClustering.UniformProbe
