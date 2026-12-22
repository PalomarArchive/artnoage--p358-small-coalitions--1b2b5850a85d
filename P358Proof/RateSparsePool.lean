module

public import P358Proof.RateSparseCore

@[expose] public section


/-! The sum of the label masses over all possible labels. -/
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}

def pool (w : Finset (V n)) (A : V n → Finset (Fin n)) (k : ℕ) (r : Finset (Fin n)) :=
  if r.card ≤ k then carriers w A r else ∅

lemma mem_pool {w : Finset (V n)} {A : V n → Finset (Fin n)} {k : ℕ}
    {r : Finset (Fin n)} {x : V n} :
    x ∈ pool w A k r ↔ x ∈ w ∧ r ∈ labels (A x) k := by
  by_cases h : r.card ≤ k <;> simp [pool, h, carriers]

lemma pool_mass (w : Finset (V n)) {A : V n → Finset (Fin n)} {K : ℕ}
    (hA : ∀ x, (A x).card ≤ K) (k : ℕ) :
    (∑ r, ((pool w A k r).card:ℝ)) ≤ ((K:ℝ)+1)^k * w.card := by
  have he (r : Finset (Fin n)) : pool w A k r = w.filter fun x ↦ r ∈ labels (A x) k := by
    ext x; rw [mem_pool, mem_filter]
  simp_rw [he, ← sum_boole]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ w, ((K:ℝ)+1)^k := sum_le_sum fun x _ ↦ labels_mass (hA x) k
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end P358.SparseDyadic
end
