module

public import UniformSelect
public import UniformPropensity
public import UniformBitsExpr
public import UniformPathPosterior

/-! One uniform pass producing all the slots of the posterior lookup on
every Boolean input, even when the two degree conventions disagree. -/

@[expose] public section
namespace GraphClustering.UniformDyadic

open Finset Degree GraphSample Inference
variable {ℓ n d : ℕ} [NeZero ℓ]

structure Pass (ℓ n : ℕ) where
  freq : Fin (2*ℓ) → NetEval.Expr (GraphSlot n)
  fit : UniformGrid.Program ℓ
  prob : Fin n → Fin ℓ → NetEval.Expr (GraphSlot n)
  path : Fin n → Fin ℓ → NetEval.Expr (GraphSlot n)
  seed : Uniform.Expr (Fin (Path.Color.width (n^3)))
  pick : Fin ℓ → NetEval.Expr (Option (Fin ℓ))
  aux : NetEval.Expr (AuxSlot ℓ)

def generate (ℓ n : ℕ) [NeZero ℓ] (hd : 0 < d) : Pass ℓ n where
  freq j := freqExpr n j.val
  fit := UniformGrid.program ℓ d (UniformFit.mesh n) hd (UniformFit.mesh_pos n)
  prob := graphPosterior hd
  path := pathPosterior hd
  seed := UniformBits.endpointExpr n id
  pick := selectExpr
  aux := auxExpr ℓ

noncomputable section
namespace Pass
variable (P : Pass ℓ n) (F : Classes ℓ) (g : Graph n) (z : BitPosterior.Words n)

def feed := (F.δ,F.R,fun j => (P.freq j).eval (graphInput F.δ F.R g))
def q (v : Fin n) := fun i => (P.prob v i).eval (graphInput F.δ F.R g)
def u (v : Fin n) := P.seed.eval (fun j => Path.Color.bit (z v j))
def hot (v : Fin n) := fun i => (P.pick i).eval (selectInput (P.q F g v) (P.u z v))
def run (v : Fin n) : BitPosterior.Slot ℓ → ℝ
  | .probability i => P.q F g v i
  | .endpoint i => (P.path v i).eval (graphInput F.δ F.R g)
  | .selected i => P.hot F g z v i
  | .propensity => P.aux.eval (auxInput (P.fit.eval (P.feed F g)) (P.hot F g z v))

def Safe :=
  (∀ j, (P.freq j).safe (graphInput F.δ F.R g)) ∧ P.fit.safe (P.feed F g) ∧
  ∀ v, P.seed.safe (fun j => Path.Color.bit (z v j)) ∧
    P.aux.safe (auxInput (P.fit.eval (P.feed F g)) (P.hot F g z v)) ∧
    ∀ i, (P.prob v i).safe (graphInput F.δ F.R g) ∧
      (P.path v i).safe (graphInput F.δ F.R g) ∧
      (P.pick i).safe (selectInput (P.q F g v) (P.u z v))

def work := (∑ j, (P.freq j).ops) + P.fit.work +
  (∑ v, ∑ i, (P.prob v i).ops) + (∑ v, ∑ i, (P.path v i).ops) +
  n * (P.seed.cost + (∑ i, (P.pick i).ops) + P.aux.ops + Path.Color.width (n^3))

end Pass

theorem seed_point (z : BitPosterior.Word n) :
    (UniformBits.endpointExpr n id).eval (fun i => Path.Color.bit (z i)) =
      BitPosterior.point z := by
  rw [UniformBits.endpointExpr_eval (fun i => Path.Color.bit (z i)) n id z (fun _ => rfl),UniformBits.point_eq]
  change BitPosterior.point ((BitPosterior.index n).symm (BitPosterior.index n z)) = _
  rw [Equiv.symm_apply_apply]

theorem point_range (z : BitPosterior.Word n) : BitPosterior.point z ∈ Set.Ico (0:ℝ) 1 := by
  have hx : BitPosterior.point z = UniformBits.point z := by
    rw [← seed_point,UniformBits.endpointExpr_eval (fun i => Path.Color.bit (z i)) n id z (fun _ => rfl)]
  rw [hx,UniformBits.point]
  have h : UniformBits.readWord (n^3) z < BitPosterior.N n := (UniformBits.index n z).isLt
  have hn : 0 < (BitPosterior.N n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h)
  exact ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast h)⟩

theorem pass_correct (F : Classes ℓ) (g : Graph n) (hn : 0 < n) (z : BitPosterior.Words n) :
    let P := generate ℓ n (NetFit.scale_pos F.δ F.R)
    P.Safe F g z ∧ P.fit.eval (P.feed F g) = CandidateNet.fit F g ∧
      P.run F g z = BitPosterior.output F g z := by
  intro P
  obtain ⟨η,hη⟩ := F.nonempty
  have hg := graph_posterior F.positive (CandidateNet.limits F).1 (F.box _ hη) g
  have hp := path_posterior F.positive (CandidateNet.limits F).1 (F.box _ hη) g
  have hf : P.feed F g = (F.δ,F.R,histogram ℓ g) :=
    Prod.ext rfl (Prod.ext rfl (funext fun j => freqExpr_eval _ _ g j.val))
  have he : P.fit.eval (P.feed F g) = CandidateNet.fit F g := by
    rw [hf]
    exact (UniformGrid.dyadic_fit F.δ F.R hn (histogram ℓ g)).2.2.1
  have hq (v : Fin n) : P.q F g v = GraphSample.row F g v := funext fun i => (hg v i).1
  have hu (v : Fin n) : P.u z v = BitPosterior.point (z v) := seed_point _
  have hh (v : Fin n) : P.hot F g z v = Path.Color.hot (BitPosterior.draws F g z v) := by
    funext i
    rw [Pass.hot,hq,hu]
    exact selectExpr_eval (row_nonneg F g v) (row_total F g v) (point_range _) i
  refine ⟨⟨fun _ => freqExpr_safe _ hn _,UniformGrid.program_safe _ _ _,?_⟩,he,?_⟩
  · intro v
    refine ⟨UniformBits.endpointExpr_safe _ _ _,?_,fun i =>
      ⟨(hg v i).2.1,(hp v i).2.1,selectExpr_safe _ _⟩⟩
    rw [he]
    exact auxExpr_safe (half_pos F.positive) (CandidateNet.fit_box F hn g) _
  funext v s
  cases s with
  | probability i => exact congrFun (hq v) i
  | endpoint i => exact (hp v i).1
  | selected i => exact congrFun (hh v) i
  | propensity =>
    rw [Pass.run,he,hh]
    exact auxExpr_eval _ _

def passBound (d ℓ n : ℕ) :=
  2*ℓ * freqCost ℓ n + fitBound d ℓ n +
    ℓ * graphCost d ℓ 1 * n^(2 * (2*ℓ-1) + 15) +
    ℓ * graphCost d ℓ 1 * n^(2 * (2*ℓ-1) + 15) +
    n * (7*n^3+6 + ℓ * selectCost ℓ + (8*ℓ+3) + n^3)

theorem pass_bound (ℓ : ℕ) [NeZero ℓ] (hd : 0 < d) (hn : 0 < n) :
    (generate ℓ n hd).work ≤ passBound d ℓ n := by
  have hf : (∑ j : Fin (2*ℓ), (freqExpr n j.val).ops) ≤ 2*ℓ * freqCost ℓ n := by
    simpa using sum_le_sum (s := univ) fun j _ => freqExpr_ops (ℓ := ℓ) n j
  have hs : (∑ i : Fin ℓ, (selectExpr i).ops) ≤ ℓ * selectCost ℓ := by
    simpa using sum_le_sum (s := univ) fun i _ => selectExpr_ops (ℓ := ℓ) i
  have hw := (UniformGrid.program_work ℓ hd (UniformFit.mesh_pos n)).trans
    (UniformFit.fit_work_bound ℓ _ hn)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hf hw)
    (graphPosterior_poly hd hn)) (pathPosterior_poly hd hn)) (Nat.mul_le_mul_left n
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (UniformBits.endpointExpr_cost n id)
        hs) (auxExpr_ops ℓ)) (Path.Color.width_le _)))

theorem pass_poly (ℓ : ℕ) [NeZero ℓ] (hd : 0 < d) (hn : 0 < n) :
    (generate ℓ n hd).work ≤ passBound d ℓ 1 * n^(2 * (2*ℓ-1) + 15) := by
  refine (pass_bound ℓ hd hn).trans ?_
  let k := 2 * (2*ℓ-1) + 15
  have h (j : ℕ) (hj : j ≤ k) := Nat.pow_le_pow_right hn hj
  have h1 : n ≤ n^k := by simpa using h 1 (by unfold k; omega)
  have h2 := h 2 (by unfold k; omega)
  have h3 := h 3 (by unfold k; omega)
  have h4 := h 4 (by unfold k; omega)
  have hf : freqCost ℓ n ≤ freqCost ℓ 1 * n^k := by
    unfold freqCost equalCost degreeCost
    nlinarith only [h1,h2,h3,Nat.mul_le_mul_left ℓ h1, Nat.one_le_pow k n hn]
  have hw : fitBound d ℓ n ≤ fitBound d ℓ 1 * n^k := by
    unfold fitBound
    rw [one_pow,mul_one]
    exact Nat.mul_le_mul_left _ (h _ (by unfold k; omega))
  unfold passBound
  conv => rhs; rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (by rw [Nat.mul_assoc (2*ℓ) (freqCost ℓ 1)]; exact Nat.mul_le_mul_left _ hf) hw)
    (by simp)) (by simp)) ?_
  change _ ≤ _ * n^k
  nlinarith only [h1, h4, Nat.mul_le_mul_left (ℓ * selectCost ℓ) h1, Nat.mul_le_mul_left ℓ h1]


end
end GraphClustering.UniformDyadic
