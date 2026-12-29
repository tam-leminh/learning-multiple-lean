module

public import NetWorkScalar
public import NetGrid
public import ProfileDistinct

/-! Inputs and arithmetic for the mesh, adjusted parameters and covariance. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.Cube GraphClustering.NetEval
open scoped Topology Classical
namespace GraphClustering.CandidateNet.Work

variable {ℓ n : ℕ} {δ R τ₀ τ B : ℝ} {g : Given} {i : Index ℓ n}


structure Args (ℓ : ℕ) where
  fit : Param ℓ
  info : Info
  M : ℝ
  D : ℝ
  s : ℝ

inductive Source (ℓ : ℕ) where
  | literal (a : ℝ)
  | weight (i : Fin ℓ)
  | rate (i : Fin ℓ)
  | interaction
  | strength
  | moment
  | M
  | D
  | spacing

def env (x : Args ℓ) : Source ℓ → ℝ
  | .literal a => a
  | .weight i => x.fit.1 i
  | .rate i => x.fit.2 i
  | .interaction => x.info.interaction
  | .strength => x.info.strength
  | .moment => x.info.moment
  | .M => x.M
  | .D => x.D
  | .spacing => x.s

def Domain (δ R : ℝ) (x : Args ℓ) := InBox δ R x.fit ∧ 0 < x.s ∧ 1 ≤ x.D

def raw (g : Given) (i : Index ℓ n) (x : Args ℓ) := grid g x.info i

def pass (g : Given) (i : Index ℓ n) (x : Args ℓ) := 1/2 ≤ massQ x.fit (raw g i x)

def point (g : Given) (i : Index ℓ n) (x : Args ℓ) := adjust x.fit (raw g i x)

def Passed (δ R : ℝ) (g : Given) (i : Index ℓ n) (x : Args ℓ) :=
  Domain δ R x ∧ pass g i x

def massOps (ℓ : ℕ) := ℓ * 6 + 1

def pointOps (ℓ : ℕ) := 3 + (massOps ℓ + 1) + 1

def meanOps (ℓ : ℕ) := ℓ * 4 + 1

def cgOps (ℓ : ℕ) := (ℓ * 6 + 1) + meanOps ℓ + 1

def sumOps (ℓ : ℕ) := ℓ * (1 + pointOps ℓ + 1 + 1) + 1

def covOps (ℓ : ℕ) := (ℓ * (3 + pointOps ℓ + 1 + 1) + 1) + meanOps ℓ + 1 + 1 + 1

variable {P : Args ℓ → Prop}

theorem literal (a : ℝ) : Scalar env P (fun _ => a) 1 :=
  Scalar.read env (.literal a)

theorem weight (j : Fin ℓ) : Scalar env P (fun x => x.fit.1 j) 1 :=
  Scalar.read env (.weight j)

theorem rate (j : Fin ℓ) : Scalar env P (fun x => x.fit.2 j) 1 :=
  Scalar.read env (.rate j)

theorem eval_mean : Scalar env P (fun x => mean x.fit) (meanOps ℓ) :=
  Scalar.sum_fin (fun (x : Args ℓ) (j : Fin ℓ) => x.fit.1 j * x.fit.2 j) fun j => (weight j).mul (rate j)

theorem eval_cg (h : ∀ x, P x → 0 < mean x.fit) :
    Scalar env P (fun x => cg x.fit) (cgOps ℓ) :=
  (Scalar.sum_fin (fun (x : Args ℓ) (j : Fin ℓ) => x.fit.1 j * x.fit.2 j ^ 2)
    fun j => (weight j).mul (rate j).sq).div eval_mean h

theorem raw_q (hn : 0 < n) (g : Given) (i : Index ℓ n) (j : Fin ℓ) :
    Scalar env P (fun x => (raw g i x).1 j) 3 :=
  (literal (i.1 j)).div (literal n) (by intros; positivity)

theorem raw_r (hn : 0 < n) (g : Given) (i : Index ℓ n) (j : Fin ℓ) :
    Scalar env P (fun x => (raw g i x).2.1 j) 3 :=
  (literal (i.2.1 j)).div (literal n) (by intros; positivity)

theorem raw_t (hn : 0 < n) (g : Given) (i : Index ℓ n) :
    Scalar env P (fun x => (raw g i x).2.2) 3 := by
  by_cases hg : g 0 = true
  · refine ((Scalar.read env .interaction).mono (by decide : 1 ≤ 3)).congr ?_
    exact fun _ _ => by simp [raw,grid,hg,env]
  let a : ℝ := if i.2.2.1 then (i.2.2.2 : ℝ) else -(i.2.2.2 : ℝ)
  refine ((literal a).div (literal n) (by intros; positivity)).congr ?_
  intro x _
  simp only [a,raw,grid,ite_eq_right hg]
  split <;> simp [neg_div]

theorem raw_mass (hn : 0 < n) (g : Given) (i : Index ℓ n) :
    Scalar env P (fun x => massQ x.fit (raw g i x)) (massOps ℓ) :=
  Scalar.sum_fin (fun (x : Args ℓ) (j : Fin ℓ) => x.fit.1 j * (raw g i x).1 j) fun j =>
    (weight j).mul (raw_q hn g i j)

theorem gate_mass (hn : 0 < n) (g : Given) (i : Index ℓ n) :
    Tests env P (pass g i) (1+massOps ℓ+3) :=
  (literal (1/2)).le (raw_mass hn g i)

theorem pass.pos {x : Args ℓ} (h : pass g i x) : 0 < massQ x.fit (raw g i x) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) h

theorem point_q (hn : 0 < n) (h : ∀ x, P x → pass g i x) (j : Fin ℓ) :
    Scalar env P (fun x => (point g i x).1 j) (pointOps ℓ) := by
  have hh := (raw_q (P := P) hn g i j).div (raw_mass hn g i) (fun x hx => (h x hx).pos)
  exact hh.mono (by unfold pointOps; omega)

theorem point_r (hn : 0 < n) (h : ∀ x, P x → pass g i x) (j : Fin ℓ) :
    Scalar env P (fun x => (point g i x).2.1 j) (pointOps ℓ) :=
  (raw_r hn g i j).div
    ((raw_mass hn g i).sqrt fun x hx => (h x hx).pos.le)
    (fun x hx => sqrt_pos.mpr (h x hx).pos)

theorem point_t (hn : 0 < n) (g : Given) (i : Index ℓ n) :
    Scalar env P (fun x => (point g i x).2.2) (pointOps ℓ) :=
  (raw_t hn g i).mono (by unfold pointOps; omega)

theorem point_mass (hn : 0 < n) (h : ∀ x, P x → pass g i x) :
    Scalar env P (fun x => massQ x.fit (point g i x)) (sumOps ℓ) :=
  Scalar.sum_fin (fun (x : Args ℓ) (j : Fin ℓ) => x.fit.1 j * (point g i x).1 j)
    fun j => (weight j).mul (point_q hn h j)

theorem point_root (hn : 0 < n) (h : ∀ x, P x → pass g i x) :
    Scalar env P (fun x => root x.fit (point g i x)) (sumOps ℓ) :=
  Scalar.sum_fin (fun (x : Args ℓ) (j : Fin ℓ) => x.fit.1 j * (point g i x).2.1 j)
    fun j => (weight j).mul (point_r hn h j)

theorem point_cov (hn : 0 < n) (h : ∀ x, P x → pass g i x)
    (hm : ∀ x, P x → 0 < mean x.fit) :
    Scalar env P (fun x => covariance x.fit (point g i x)) (covOps ℓ) :=
  ((Scalar.sum_fin (fun (x : Args ℓ) (j : Fin ℓ) =>
      x.fit.1 j * x.fit.2 j * (point g i x).1 j)
    fun j => ((weight j).mul (rate j)).mul (point_q hn h j)).div eval_mean hm).sub
      (Scalar.one _)

theorem point_input (hn : 0 < n) (h : ∀ x, P x → pass g i x) (s : Slot ℓ) :
    Scalar env P (fun x => input (x.fit,point g i x) s) (pointOps ℓ) := by
  have hl : 1 ≤ pointOps ℓ := by unfold pointOps; omega
  cases s with
  | weight j => exact (weight j).mono hl
  | rate j => exact (rate j).mono hl
  | q j => exact point_q hn h j
  | r j => exact point_r hn h j
  | interaction => exact point_t hn g i

theorem eval_slack : Scalar env P (fun x => x.M * x.s^2) 5 :=
  (Scalar.read env .M).mul (Scalar.read env .spacing).sq

theorem eval_radius : Scalar env P (fun x => x.D * x.s) 3 :=
  (Scalar.read env .D).mul (Scalar.read env .spacing)

end GraphClustering.CandidateNet.Work
end
