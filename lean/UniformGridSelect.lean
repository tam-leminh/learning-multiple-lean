module

public import UniformGridPoint

/-! Generating the box tests, score comparisons, and unique winning grid coordinates. -/

@[expose] public section
open Finset GraphClustering.NetFit GraphClustering.NetEval
namespace GraphClustering.UniformGrid

variable {ℓ d n : ℕ} [NeZero ℓ]

def halfLower (ℓ : ℕ) : Build (ℓ := ℓ) (fun x => x.1/2) 5 :=
  ((Build.var (.lower (ℓ := ℓ))).div ((Build.one ℓ).add (Build.one ℓ))
    (fun _ => by norm_num)).congr fun _ => by norm_num [NetFit.read]

def plusUpper (ℓ : ℕ) : Build (ℓ := ℓ) (fun x => x.2.1+1) 3 :=
  (Build.var .upper).add (Build.one ℓ)

def gapCheck (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) (i j : Fin ℓ) :
    Check (ℓ := ℓ) (fun x => i < j → (point (d*n) c).2 i+x.1/2 ≤ (point (d*n) c).2 j)
      (2*pointWork ℓ d n+11) :=
  if hij : i < j then
    Check.change ((Check.le ((rate hd hn c i).add (halfLower ℓ)) (rate hd hn c j)).mono
      (by omega : _ ≤ 2*pointWork ℓ d n+11)) fun _ => by simp [hij]
  else ((Build.one ℓ).mono (by omega)).congr fun _ => by simp [hij]

def rowCheck (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) (i : Fin ℓ) :
    let θ := point (d*n) c
    let W := pointWork ℓ d n
    Check (ℓ := ℓ) (fun x => x.1/2 ≤ θ.1 i ∧ θ.1 i ≤ 1 ∧ x.1/2 ≤ θ.2 i ∧
      θ.2 i ≤ x.2.1+1 ∧ ∀ j, i < j → θ.2 i + x.1/2 ≤ θ.2 j)
        (4*W+ℓ*(2*W+12)+39) := by
  let w := weight hd hn c i
  let r := rate hd hn c i
  let g := Check.allFin
    (fun j (x : Data ℓ) => i < j → (point (d*n) c).2 i+x.1/2 ≤ (point (d*n) c).2 j)
    (gapCheck hd hn c i)
  refine (Check.both (Check.le (halfLower ℓ) w) (Check.both (Check.le w (Build.one ℓ))
    (Check.both (Check.le (halfLower ℓ) r) (Check.both (Check.le r (plusUpper ℓ)) g)))).mono ?_
  rw [show 2*pointWork ℓ d n+11+1 = 2*pointWork ℓ d n+12 by omega]
  omega

def boxCheck (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) :
    Check (fun x => eligible x c) (boxWork ℓ d n) := by
  let cond := fun i (x : Data ℓ) => x.1/2 ≤ (point (d*n) c).1 i ∧ (point (d*n) c).1 i ≤ 1 ∧ x.1/2 ≤ (point (d*n) c).2 i ∧
    (point (d*n) c).2 i ≤ x.2.1+1 ∧ ∀ j, i < j → (point (d*n) c).2 i + x.1/2 ≤ (point (d*n) c).2 j
  refine Check.change (Check.allFin cond (rowCheck hd hn c)) fun x => ?_
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, point_total _ _,
    fun i => (h i).2.2.1, fun i => (h i).2.2.2.1, fun i => (h i).2.2.2.2⟩,
    fun h i => ⟨h.weight i,h.weight_le i,h.rate i,h.rate_le i,h.gap i⟩⟩

def keyCheck (hd : 0 < d) (hn : 0 < n) (i j : Index ℓ d n) :
    Check (fun x => key x i ≤ key x j) (2*scoreWork ℓ d n+5) := by
  let u := scoreExpr hd hn i
  let v := scoreExpr hd hn j
  by_cases hij : precedes i j
  · refine Check.change ((Check.le u v).mono (by omega : _ ≤ 2*scoreWork ℓ d n+5))
      fun x => ?_
    unfold precedes at hij
    rw [key,key,Prod.Lex.le_iff]
    simp only [ofLex_toLex,hij,and_true]
    exact le_iff_lt_or_eq
  · refine Check.change ((Check.neg (Check.le v u)).mono
      (by omega : _ ≤ 2*scoreWork ℓ d n+5)) fun x => ?_
    unfold precedes at hij
    rw [key,key,Prod.Lex.le_iff]
    simp only [ofLex_toLex,hij,and_false,or_false,not_le]

def flagExpr (hd : 0 < d) (hn : 0 < n) (i : Index ℓ d n) :
    Build (fun x => flag x i) (winnerWork ℓ d n) :=
  Check.both (boxCheck hd hn i)
    (Check.allEnum (codes ℓ d n) (codes_nodup ..) (codes_enum ..) (codes_length ..)
      (fun j x => eligible x j → key x i ≤ key x j)
      (fun j => Check.imp (boxCheck hd hn j) (keyCheck hd hn i j)))

def selectWeight (hd : 0 < d) (hn : 0 < n) (k : Fin ℓ) :
    Build (fun x => (select d n x).1 k) (coordWork ℓ d n) :=
  Build.sumEnum (codes ℓ d n) (codes_nodup ..) (codes_enum ..) (codes_length ..)
    (F := fun i x => flag x i * (point (d*n) i).1 k)
    (fun i => (flagExpr hd hn i).mul (weight hd hn i k))

def selectRate (hd : 0 < d) (hn : 0 < n) (k : Fin ℓ) :
    Build (fun x => (select d n x).2 k) (coordWork ℓ d n) :=
  Build.sumEnum (codes ℓ d n) (codes_nodup ..) (codes_enum ..) (codes_length ..)
    (F := fun i x => flag x i * (point (d*n) i).2 k)
    (fun i => (flagExpr hd hn i).mul (rate hd hn i k))

end GraphClustering.UniformGrid
