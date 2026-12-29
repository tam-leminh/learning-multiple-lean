module

public import UniformRawCacheBase

/-! The posterior tables and color indicators are materialized in finite
buffers before they are consumed by subsequent stages. -/

@[expose] public section
noncomputable section
namespace GraphClustering.UniformRaw.Cache

open Degree UniformDyadic GraphSample Inference
variable {ℓ n L R : ℕ}

abbrev Registers (ℓ n : ℕ) := Param ℓ × (Fin n → BitPosterior.Slot ℓ → ℝ)

def posterior (P : Pass ℓ n) (F : Classes ℓ) (g : Graph n) (z : BitPosterior.Words n) :
    Step (Registers ℓ n) :=
  let x := graphInput F.δ F.R g
  next (charge (n * UniformBits.width (n^3))) fun _ =>
  next (buffer fun j : Fin (2*ℓ) => scalar x (P.freq j)) fun freq =>
  let y := NetFit.read (ℓ := ℓ) (F.δ,F.R,freq)
  next (buffer fun i : Fin ℓ => scalar y (P.fit.weight i)) fun w =>
  next (buffer fun i : Fin ℓ => scalar y (P.fit.rate i)) fun r =>
  next (buffer fun v : Fin n => buffer fun i : Fin ℓ => scalar x (P.prob v i)) fun q =>
  next (buffer fun v : Fin n => buffer fun i : Fin ℓ => scalar x (P.path v i)) fun h =>
  next (buffer fun v : Fin n => binary (fun j => Path.Color.bit (z v j)) P.seed) fun u =>
  next (buffer fun v : Fin n => buffer fun i : Fin ℓ =>
    scalar (selectInput (q v) (u v)) (P.pick i)) fun hot =>
  next (buffer fun v : Fin n => scalar (auxInput (w,r) (hot v)) P.aux) fun aux =>
  done ((w,r),fun v s => match s with
    | .probability i => q v i
    | .endpoint i => h v i
    | .selected i => hot v i
    | .propensity => aux v)

variable (P : Pass ℓ n) (F : Classes ℓ) (g : Graph n) (z : BitPosterior.Words n)

theorem posterior_value :
    (posterior P F g z).value = (P.fit.eval (P.feed F g),P.run F g z) := by
  simp only [posterior,next_value,buffer_value,done,scalar,binary]
  apply Prod.ext rfl
  funext v s
  cases s <;> rfl

theorem posterior_safe (h : P.Safe F g z) : (posterior P F g z).safe := by
  simp only [posterior,next_safe,buffer_value,buffer_safe,done,charge,scalar,binary]
  exact ⟨trivial,h.1,fun i => (h.2.1 i).1,fun i => (h.2.1 i).2,
    fun v i => ((h.2.2 v).2.2 i).1, fun v i => ((h.2.2 v).2.2 i).2.1,
    fun v => (h.2.2 v).1,fun v i => ((h.2.2 v).2.2 i).2.2,
    fun v => (h.2.2 v).2.1,trivial⟩

theorem posterior_work : (posterior P F g z).work = P.work := by
  simp only [posterior,next_work,buffer_work,done,charge,scalar,binary,
    Pass.work,UniformGrid.Program.work,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,UniformBits.width_eq]
  ring

def colors (p : UniformColors.Program n L R n) (b : Path.Color.Bits n L R n) :
    Step (UniformPathDP.Indicators n L R) :=
  next (charge (UniformColors.seedSize n L R n)) fun _ =>
  buffer fun k : Fin L => buffer fun r : Fin R => buffer fun v : Fin n =>
    buffer fun a : Fin (k.val+2) => binary (UniformColors.input b) (p.code k r v a)

variable (p : UniformColors.Program n L R n) (b : Path.Color.Bits n L R n)

theorem colors_value : (colors p b).value = p.eval b := by
  simp only [colors,next_value,buffer_value,binary]
  rfl

theorem colors_safe (h : p.Safe b) : (colors p b).safe := by
  simp only [colors,next_safe,buffer_safe,binary,charge]
  exact ⟨trivial,h⟩

theorem colors_work : (colors p b).work = p.work := by
  simp only [colors,next_work,buffer_work,binary,charge]
  rfl

end GraphClustering.UniformRaw.Cache
end
