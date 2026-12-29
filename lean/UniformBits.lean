module

public import GraphBitPosterior

/-! Executable little-endian bijections. All dimension computations use natural
arithmetic. In particular no enumeration chosen by cardinality is evaluated. -/

@[expose] public section
open Finset
namespace GraphClustering.UniformBits
open GraphSample
variable {j k n m L R T : ℕ}

def index (n : ℕ) : BitPosterior.Word n ≃ Fin (BitPosterior.N n) :=
  indexOfSize n _ (BitPosterior.N_eq n)

theorem index_val (z : BitPosterior.Word n) : (index n z).val = read z :=
  readWord_eq (n^3) z

theorem wordCode_val (z : Path.Color.Word j) : join j (wordCode j z) = read z :=
  (join_split j (readWord j z) (by rw [readWord_eq]; exact read_lt z)).trans (readWord_eq j z)

end GraphClustering.UniformBits
