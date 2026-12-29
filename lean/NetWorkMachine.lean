module

public import NetWorkScan

/-! Candidate programs use a fixed list of scalar trees and a separation test.
The input determines which rows survive and how far the scans go. No set
conversion or ordering of real numbers is needed for the output. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.Cube GraphClustering.NetEval
open scoped Topology Classical
namespace GraphClustering.CandidateNet.Work

variable {ℓ n : ℕ} {δ R τ₀ τ B : ℝ} {g : Given} {i : Index ℓ n}


structure Machine (ℓ : ℕ) where
  rows : List (Row ℓ)
  radius : Expr (Source ℓ)
  sep : Expr (CompareSlot ℓ)

def Machine.kept (c : Machine ℓ) (x : Args ℓ) := c.rows.filterMap (fun a => a.run x)

def Machine.run (c : Machine ℓ) (x : Args ℓ) :=
  select c.sep (c.radius.eval (env x)) (c.kept x)

def Machine.Safe (c : Machine ℓ) (x : Args ℓ) : Prop :=
  c.radius.safe (env x) ∧ (∀ a ∈ c.rows, a.Safe x) ∧
    ∀ e f : Triple ℓ, c.sep.safe (pairEnv (c.radius.eval (env x),e,f))

def filterWork : List (Row ℓ) → ℕ
  | [] => 1
  | a :: as => a.work + filterWork as + 8

/-- Include list traversal and insertion, the radius calculation, all row
instructions, the nested survivor scans, and a final write of every output
coordinate, even when a packet already exists in memory. -/
def Machine.work (c : Machine ℓ) (x : Args ℓ) :=
  charge c.radius + filterWork c.rows +
    selectWork c.sep (c.radius.eval (env x)) (c.kept x) +
    (c.run x).length * (2*ℓ + 8) + 16

def meshSize (ℓ n : ℕ) := (2*n+1)^ℓ * (2*n+1)^ℓ * 2 * (n+1)

def workBound (ℓ n : ℕ) :=
  6 + (1 + meshSize ℓ n * (rowBound ℓ n + 8)) +
    (1 + meshSize ℓ n * (meshSize ℓ n * (2 * sepOps ℓ + 8) + 9)) +
    meshSize ℓ n * (2*ℓ + 8) + 16

def Sized (c : Machine ℓ) (n : ℕ) : Prop :=
  c.radius.ops ≤ 3 ∧ c.sep.ops ≤ sepOps ℓ ∧ c.rows.length ≤ meshSize ℓ n ∧
    ∀ a ∈ c.rows, a.work ≤ rowBound ℓ n

theorem filter_bound (xs : List (Row ℓ)) (h : ∀ a ∈ xs, a.work ≤ rowBound ℓ n) :
    filterWork xs ≤ 1 + xs.length * (rowBound ℓ n + 8) := by
  induction xs with
  | nil => simp [filterWork]
  | cons a xs ih =>
    have hp := h a (List.mem_cons_self ..)
    have hh := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [filterWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem Sized.cost {c : Machine ℓ} (h : Sized c n) (x : Args ℓ) :
    c.work x ≤ workBound ℓ n := by
  obtain ⟨hr,hs,hl,ha⟩ := h
  have hh : (c.kept x).length ≤ meshSize ℓ n := (List.length_filterMap_le _ _).trans hl
  have hc := (charge_le c.radius).trans (Nat.mul_le_mul_left 2 hr)
  have hf := (filter_bound c.rows ha).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1)
  have hg := select_bound c.sep (c.radius.eval (env x)) (c.kept x) _ hh
  have hu := (select_length c.sep (c.radius.eval (env x)) (c.kept x)).trans hh
  unfold Machine.work workBound Machine.run
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc hf)
    (hg.trans ?_)) (Nat.mul_le_mul_right _ hu)) _
  gcongr

structure Implements (c : Machine ℓ) (δ R τ₀ τ B : ℝ) (g : Given) (l : List (Index ℓ n)) :
    Prop where
  sized : Sized c n
  radius : ∀ x, Domain δ R x →
    c.radius.safe (env x) ∧ c.radius.eval (env x) = x.D*x.s
  sep : Separates c.sep
  rows : ∃ f : Index ℓ n → Row ℓ, c.rows = l.map f ∧
    ∀ i x, Domain δ R x → (f i).Correct τ₀ τ B g i x

theorem machine_exists [NeZero ℓ] (hn : 0 < n) (hδ : 0 < δ) (hc : Certified ℓ n δ R τ B)
    (τ₀ : ℝ) (g : Given) (l : List (Index ℓ n)) (hl : l.length ≤ meshSize ℓ n) :
    ∃ c : Machine ℓ, Implements c δ R τ₀ τ B g l := by
  choose f hf using row_exists hn hδ hc τ₀ g
  obtain ⟨t,ht,ht'⟩ := eval_radius (P := Domain δ R (ℓ := ℓ))
  obtain ⟨s,hs,hs'⟩ := sep_exists ℓ
  let c : Machine ℓ := ⟨l.map f,t,s⟩
  refine ⟨c,⟨⟨ht,hs,?_,?_⟩,ht',hs',⟨f,rfl,fun i => (hf i).2⟩⟩⟩
  · exact (List.length_map f).le.trans hl
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (hf i).1

variable {x : Args ℓ} {c : Machine ℓ} {l : List (Index ℓ n)}


def keptAt (l : List (Index ℓ n)) (τ₀ τ B : ℝ) (g : Given) (x : Args ℓ) :=
  l.filterMap (entry x.fit τ₀ τ B g x.info (x.M * x.s^2))

theorem Domain.radius (h : Domain δ R x) : 0 ≤ x.D*x.s :=
  mul_nonneg (zero_le_one.trans h.2.2) h.2.1.le

theorem Implements.kept_eq (h : Implements c δ R τ₀ τ B g l) (hx : Domain δ R x) :
    c.kept x = (keptAt l τ₀ τ B g x).map (pack x) := by
  obtain ⟨f,hf,he⟩ := h.rows
  rw [Machine.kept,hf,List.filterMap_map,keptAt,List.map_filterMap]
  exact List.filterMap_congr rfl fun i _ => (he i x hx).output

theorem Implements.safe (h : Implements c δ R τ₀ τ B g l) (hx : Domain δ R x) :
    c.Safe x := by
  refine ⟨(h.radius x hx).1,?_,?_⟩
  · obtain ⟨f,hf,he⟩ := h.rows
    rw [hf]
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (he i x hx).safe
  · intro e f
    rw [(h.radius x hx).2]
    exact (h.sep (x.D*x.s,e,f) hx.radius).1

theorem Implements.outputs (h : Implements c δ R τ₀ τ B g l) (hx : Domain δ R x) :
    ((c.run x).map Prod.fst).Nodup ∧
    ((c.run x).map Prod.fst).toFinset = thin (x.D*x.s) (keptAt l τ₀ τ B g x) ∧
    ∀ a ∈ c.run x, a.2 = covariance x.fit a.1 := by
  rw [Machine.run,(h.radius x hx).2,h.kept_eq hx]
  refine ⟨select_nodup h.sep hx.radius _,?_,?_⟩
  · rw [select_eq h.sep hx.radius,List.map_map]
    exact congrArg (thin _) (List.map_id _)
  · intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (select_mem _ _ _ _ ha)
    rfl

theorem Implements.mem_iff (h : Implements c δ R τ₀ τ B g l) (hx : Domain δ R x)
    (e : Triple ℓ) (v : ℝ) :
    (e,v) ∈ c.run x ↔ e ∈ thin (x.D*x.s) (keptAt l τ₀ τ B g x) ∧ v = covariance x.fit e := by
  obtain ⟨_,he,hv⟩ := h.outputs hx
  rw [← he,List.mem_toFinset,List.mem_map]
  constructor
  · intro h'
    exact ⟨⟨(e,v),h',rfl⟩,hv _ h'⟩
  · rintro ⟨⟨⟨e',v'⟩,hm,rfl⟩,rfl⟩
    exact (Prod.ext rfl (hv _ hm) : (e',v') = (e',covariance x.fit e')) ▸ hm

end GraphClustering.CandidateNet.Work
end
