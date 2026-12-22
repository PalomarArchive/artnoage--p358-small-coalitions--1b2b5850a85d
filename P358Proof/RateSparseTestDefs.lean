module

public import P358Proof.RateSparseSign

@[expose] public section


/-! Uniform slice densities and the product-law tests used in the label comparison. -/

noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical

variable {n : ℕ} {R : Type*}

/-- Uniform probability of membership in g after additionally revealing all votes in T. -/
def sliceG (g : Finset (V n)) (T : Finset (Fin n)) (z : Atom n) : ℝ :=
  count g (z.1 \ T) z.2 / 2 ^ (z.1 \ T).card

/-- Squared biases on the coordinates that are still hidden. -/
def biasCost (w : Finset (V n)) (T : Finset (Fin n)) (z : Atom n) : ℝ :=
  ∑ i ∈ z.1 \ T, (bias w z.1 z.2 i) ^ 2

/-- A tilted indicator supported on a label's event and its observation list. -/
def labelTest (w : Finset (V n)) (g : R → Finset (V n)) (T : R → Finset (Fin n))
    (available : R → Atom n → Prop) (r : R) (z : Atom n) : ℝ :=
  if available r z ∧ z.2 ∈ g r then
    exp ((-log (sliceG (g r) (T r) z) - biasCost w (T r) z) / 2)
  else 0

lemma sliceG_nonneg (g : Finset (V n)) (T : Finset (Fin n)) (z : Atom n) :
    0 ≤ sliceG g T z := by
  unfold sliceG count
  positivity

lemma sliceG_pos {g : Finset (V n)} (T : Finset (Fin n)) {z : Atom n} (hz : z.2 ∈ g) :
    0 < sliceG g T z :=
  div_pos (count_pos _ hz) (by positivity)

lemma labelTest_nonneg (w : Finset (V n)) (g : R → Finset (V n)) (T : R → Finset (Fin n))
    (available : R → Atom n → Prop) (r : R) (z : Atom n) :
    0 ≤ labelTest w g T available r z := by
  unfold labelTest
  split
  · exact (exp_pos _).le
  · exact le_rfl

end P358.SparseDyadic
end
