module

public import P358Proof.RateSparseJoint

@[expose] public section


/-! Conditional signed vote given the other visible votes. -/

noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}

/-- The hidden set is enlarged by i so this prediction never sees its own bit. -/
def bias (w : Finset (V n)) (s : Finset (Fin n)) (x : V n) (i : Fin n) : ℝ :=
  (∑ y ∈ cell w (insert i s) x, if y i then (1:ℝ) else -1) / count w (insert i s) x

end P358.SparseDyadic
end
