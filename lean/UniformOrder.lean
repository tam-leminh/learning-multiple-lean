module

public import CycleComputeInterp
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace GraphClustering.Uniform
open Finset

class Ordered (I : Type) where
  order : LinearOrder I

namespace Ordered
variable {I J : Type}

instance : Ordered Bool := ⟨inferInstance⟩
instance {n : ℕ} : Ordered (Fin n) := ⟨inferInstance⟩
instance : Ordered ℕ := ⟨inferInstance⟩

instance [Ordered I] : Ordered (Option I) :=
  let _ := Ordered.order (I := I)
  ⟨inferInstanceAs (LinearOrder (WithBot I))⟩

instance [Ordered I] [Ordered J] : Ordered (I × J) :=
  let _ := Ordered.order (I := I)
  let _ := Ordered.order (I := J)
  ⟨LinearOrder.lift' (fun x => toLex x) toLex.injective⟩

def items (I : Type) [Fintype I] [Ordered I] : List I :=
  let _ := Ordered.order (I := I)
  univ.sort (· ≤ ·)

theorem nodup (I : Type) [Fintype I] [Ordered I] : (items I).Nodup := by
  unfold items
  exact univ.sort_nodup _

@[simp] theorem mem [Fintype I] [Ordered I] (i : I) : i ∈ items I := by
  unfold items
  simp

@[simp] theorem length (I : Type) [Fintype I] [Ordered I] :
    (items I).length = Fintype.card I := by simp [items]

@[simp] theorem complete (I : Type) [Fintype I] [Ordered I] [DecidableEq I] :
    (items I).toFinset = univ := by ext; simp

instance [Fintype I] [Ordered I] [Ordered J] : Ordered (I → J) :=
  let _ := Ordered.order (I := J)
  ⟨LinearOrder.lift' (fun f => (items I).map f) (by
    intro f g h
    exact funext fun i => List.map_inj_left.mp h i (mem i))⟩

end Ordered
end GraphClustering.Uniform
