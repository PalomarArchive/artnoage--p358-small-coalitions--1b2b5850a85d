module

public import P358Proof.RateSparseTestDefs
public import P358Proof.RateSparseBiasCore

@[expose] public section


/-! The two capped lists of coordinates in the sparse coalition argument. -/

noncomputable section
namespace P358.SparseDyadic
open Finset
open scoped Classical

variable {n : ℕ}

/-- Coordinates with large mask-averaged prediction on the full ballot. -/
def rawA (w : Finset (V n)) (j : ℕ) (η : ℝ) (x : V n) : Finset (Fin n) :=
  univ.filter fun i ↦ η / 2 ≤ |bar w j x i|

/-- Hidden coordinates with large prediction on the observed ballot. -/
def rawC (w : Finset (V n)) (η : ℝ) (z : Atom n) : Finset (Fin n) :=
  z.1.filter fun i ↦ η ≤ |bias w z.1 z.2 i|

/-- Cap the full-ballot list independently of the observation. -/
def listA (w : Finset (V n)) (j : ℕ) (η : ℝ) (K : ℕ) (x : V n) : Finset (Fin n) :=
  if K < (rawA w j η x).card then ∅ else rawA w j η x

/-- Cap the observation list independently of the hidden votes. -/
def listC (w : Finset (V n)) (η : ℝ) (K : ℕ) (z : Atom n) : Finset (Fin n) :=
  if K < (rawC w η z).card then ∅ else rawC w η z

/-- At least one of the two lists exceeds its cap. -/
def trunc (w : Finset (V n)) (j : ℕ) (η : ℝ) (K : ℕ) (z : Atom n) : Prop :=
  K < (rawA w j η z.2).card ∨ K < (rawC w η z).card

lemma listA_card (w : Finset (V n)) (j : ℕ) (η : ℝ) (K : ℕ) (x : V n) :
    (listA w j η K x).card ≤ K := by
  unfold listA
  split
  · simp
  · exact le_of_not_gt ‹_›

lemma listC_card (w : Finset (V n)) (η : ℝ) (K : ℕ) (z : Atom n) :
    (listC w η K z).card ≤ K := by
  unfold listC
  split
  · simp
  · exact le_of_not_gt ‹_›

lemma listC_visible (w : Finset (V n)) (η : ℝ) (K : ℕ) (s : Finset (Fin n)) (x y : V n)
    (hxy : ∀ i ∉ s, x i = y i) : listC w η K (s,x) = listC w η K (s,y) := by
  have he : rawC w η (s,x) = rawC w η (s,y) := by
    refine filter_congr fun i hi ↦ ?_
    have hc : cell w s x = cell w s y := by
      ext z
      rw [mem_cell, mem_cell]
      exact and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ by
        rw [hxy k hk]
    change η ≤ |bias w s x i| ↔ η ≤ |bias w s y i|
    unfold bias count
    rw [insert_eq_of_mem hi, hc]
  unfold listC
  rw [he]

end P358.SparseDyadic
end
