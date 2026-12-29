module

public import NetFitArithmetic
public import NetFitSelect

/-! The arithmetic test for membership in the enlarged box and the
histogram loss of every code. Membership is tested on the actual
real inputs, including both bounds. Even rejected codes have defined
scores, with strictly positive denominators throughout. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open Degree NetEval

variable {ℓ d n : ℕ}

inductive Input (ℓ : ℕ) where
  | lower
  | upper
  | freq (k : Fin (2*ℓ))

def read (x : Data ℓ) : Input ℓ → ℝ
  | .lower => x.1
  | .upper => x.2.1
  | .freq k => x.2.2 k

def digitWork (d n : ℕ) := 2*(d*(d*n)) + 2*(d*n) + 3

def pointWork (ℓ d n : ℕ) := ℓ * (digitWork d n + 1) + 3 + digitWork d n

def entryWork (ℓ d n : ℕ) := 9 * rowWork ℓ (d*n) 1 (2*ℓ) * (pointWork ℓ d n + 1)

def scoreWork (ℓ d n : ℕ) := 2*ℓ * (2 * (entryWork ℓ d n + 3) + 2) + 1

def boxWork (ℓ d n : ℕ) :=
  let W := pointWork ℓ d n
  ℓ * (4 * W + ℓ * (2 * W + 12) + 40) + 1

variable [NeZero ℓ]

omit [NeZero ℓ] in
private theorem digit_checked (hd : 0 < d) (hn : 0 < n) (i : Fin (d * (d*n))) :
    Checked (read (ℓ := ℓ)) (fun _ => True) (fun _ => (i.val:ℝ) / (↑(d*n:ℕ))) (digitWork d n) := by
  refine ((Checked.nat _ i.val).div (Checked.nat _ (d*n)) (fun _ _ => by positivity)).mono ?_
  unfold digitWork
  omega

theorem point_checked (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) (i : Fin ℓ) :
    Checked (read (ℓ := ℓ)) (fun _ => True)
      (fun _ => (point (d*n) c).1 i) (pointWork ℓ d n) ∧
    Checked (read (ℓ := ℓ)) (fun _ => True)
      (fun _ => (point (d*n) c).2 i) (pointWork ℓ d n) := by
  have hraw (j : Fin ℓ) : Checked (read (ℓ := ℓ)) (fun _ => True)
      (fun _ => raw (d*n) c j) (digitWork d n) := by
    unfold raw
    split
    · exact (Checked.zero _).mono (by unfold digitWork; omega)
    · exact digit_checked hd hn _
  refine ⟨?_, (digit_checked hd hn (c.2 i)).mono (by unfold pointWork; omega)⟩
  by_cases hi : i = 0
  · simp only [point, hi, ↓reduceIte]
    exact ((Checked.one _).sub
      (Checked.sum_fin (fun _ j => raw (d*n) c j) hraw)).mono (by unfold pointWork; omega)
  · simp only [point, hi, ↓reduceIte]
    exact (hraw i).mono (by unfold pointWork; omega)

private theorem mass_checked_any (ℓ n k : ℕ) (hn : 0 < n) :
    Checked input (fun _ => True) (fun x : Sample ℓ => approxMass n 1 x.1 k)
      (9 * rowWork ℓ n 1 k) := by
  have h (i : Fin ℓ) := approxPhi_checked
    (Checked.var (P := fun _ => True) input (.rate i)) (fun _ _ => hn) 1 k
  refine (Checked.sum_fin (fun (x : Sample ℓ) i => x.1.1 i * approxPhi n 1 (x.1.2 i) k)
    (fun i => (Checked.var input (.weight i)).mul (h i))).mono ?_
  have h₁ := (work_bounds ℓ n 1 k).1
  unfold rowWork
  nlinarith

theorem entry_checked (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) (k : Fin (2*ℓ)) :
    Checked (read (ℓ := ℓ)) (fun _ => True) (fun _ => approxFirst (d*n) 1 (point (d*n) c) k)
      (entryWork ℓ d n) := by
  let φ : Data ℓ → Sample ℓ := fun _ => (point (d*n) c,0)
  refine ((mass_checked_any ℓ (d*n) k.val (Nat.mul_pos hd hn)).mono
    (Nat.mul_le_mul_left _ (rowWork_mono _ _ _ k.isLt.le))).comp (φ := φ)
      (B := pointWork ℓ d n) ?_ (fun _ _ => trivial)
  intro b
  cases b with
  | weight i => exact (point_checked hd hn c i).1
  | rate i => exact (point_checked hd hn c i).2
  | _ => exact (Checked.zero _).mono (by unfold pointWork; omega)

theorem score_checked (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) :
    Checked read (fun _ => True) (fun x => score x c) (scoreWork ℓ d n) := by
  exact Checked.sum_fin
    (fun (x : Data ℓ) k => (approxFirst (d*n) 1 (point (d*n) c) k - x.2.2 k)^2)
    (fun k => ((entry_checked hd hn c k).sub (Checked.var read (Input.freq k))).pow 2)

theorem eligible_test (hd : 0 < d) (hn : 0 < n) (c : Index ℓ d n) :
    Test read (fun x => eligible x c) (boxWork ℓ d n) := by
  let W := pointWork ℓ d n
  let θ := point (d*n) c
  have hlo : Checked (read (ℓ := ℓ)) (fun _ => True) (fun x => x.1/2) 5 := by
    refine ((Checked.var read (Input.lower (ℓ := ℓ))).div
      ((Checked.one _).add (Checked.one _)) (fun _ _ => by norm_num)).congr ?_
    intro x
    norm_num [read]
  have hup : Checked (read (ℓ := ℓ)) (fun _ => True) (fun x => x.2.1 + 1) 3 :=
    (Checked.var read (Input.upper (ℓ := ℓ))).add (Checked.one _)
  have hgap (i j : Fin ℓ) :
      Test (read (ℓ := ℓ)) (fun x => i < j → θ.2 i + x.1/2 ≤ θ.2 j) (2*W+11) := by
    by_cases h : i < j
    · refine ((Test.le (Runs.checked ((point_checked hd hn c i).2.add hlo))
        (Runs.checked (point_checked hd hn c j).2)).mono
          (by unfold W; omega : _ ≤ 2*W+11)).congr ?_
      intro x
      simp [h, θ]
    · unfold Test
      exact ((Runs.checked (Checked.one _)).mono (by omega : 1 ≤ 2*W+11)).congr
        fun _ => by simp [h]
  let req := fun (x : Data ℓ) i =>
    x.1/2 ≤ θ.1 i ∧ θ.1 i ≤ 1 ∧ x.1/2 ≤ θ.2 i ∧ θ.2 i ≤ x.2.1+1 ∧
    ∀ j, i < j → θ.2 i + x.1/2 ≤ θ.2 j
  have hreq (i : Fin ℓ) :
      Test read (fun x => req x i) (4*W + ℓ * (2*W+12) + 39) := by
    obtain ⟨hw,hr⟩ := point_checked hd hn c i
    have hg := Test.all_fin (fun (x : Data ℓ) j => i < j → θ.2 i + x.1/2 ≤ θ.2 j) (hgap i)
    refine ((Test.le (Runs.checked hlo) (Runs.checked hw)).and
      ((Test.le (Runs.checked hw) (Runs.checked (Checked.one _))).and
      ((Test.le (Runs.checked hlo) (Runs.checked hr)).and
      ((Test.le (Runs.checked hr) (Runs.checked hup)).and hg)))).mono ?_
    rw [show 2*W+11+1 = 2*W+12 by omega]
    unfold W
    omega
  refine (Test.all_fin req hreq).congr ?_
  intro x
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, point_total _ _,
    fun i => (h i).2.2.1, fun i => (h i).2.2.2.1, fun i => (h i).2.2.2.2⟩,
    fun h i => ⟨h.weight i, h.weight_le i, h.rate i, h.rate_le i, h.gap i⟩⟩

end GraphClustering.NetFit
end
