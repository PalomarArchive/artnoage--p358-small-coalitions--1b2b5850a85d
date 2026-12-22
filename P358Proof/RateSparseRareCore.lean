module

public import P358Proof.RateSparseCells
public import P358Proof.RateSparsePool

@[expose] public section


/-!
# Shared rare labels

Use an indicator from each list. The ballot indicator may depend on the whole
ballot. The other indicator depends only on the visible coordinates and mask.
Averaging by cells lets us apply Cauchy–Schwarz without assuming independence.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical

variable {n : ℕ}

/-- The two lists have a common label whose mass among the winners is at most τ^k. -/
def rareCommon (w : Finset (V n)) (A : V n → Finset (Fin n)) (C : Atom n → Finset (Fin n))
    (τ : ℝ) (k : ℕ) (z : Atom n) : Prop :=
  ∃ r ∈ labels (C z) k, z.2 ∈ carriers w A r ∧
    ((carriers w A r).card : ℝ) ≤ τ^k * w.card

namespace Rare

/-- Turn off the ballot indicator on labels that are too common. -/
def source (w : Finset (V n)) (A : V n → Finset (Fin n)) (τ : ℝ) (k : ℕ)
    (r : Finset (Fin n)) : Finset (V n) :=
  if ((carriers w A r).card : ℝ) ≤ τ^k * w.card then pool w A k r else ∅

/-- Observation-side indicator. -/
def seen (C : Atom n → Finset (Fin n)) (k : ℕ) (r : Finset (Fin n)) (z : Atom n) : ℝ :=
  if r ∈ labels (C z) k then 1 else 0

variable {w : Finset (V n)} {A : V n → Finset (Fin n)} {C : Atom n → Finset (Fin n)}
variable {τ : ℝ} {K : ℕ}

lemma source_small (w : Finset (V n)) (A : V n → Finset (Fin n)) (hτ : 0 < τ)
    (k : ℕ) (r : Finset (Fin n)) :
    ((source w A τ k r).card : ℝ) ≤ τ^k * w.card := by
  unfold source pool
  split
  · rename_i h
    split
    · exact h
    · rw [card_empty, Nat.cast_zero]; positivity
  · rw [card_empty, Nat.cast_zero]; positivity

private lemma source_sub (w : Finset (V n)) (A : V n → Finset (Fin n)) (τ : ℝ)
    (k : ℕ) (r : Finset (Fin n)) : source w A τ k r ⊆ pool w A k r := by
  unfold source
  split
  · exact Subset.rfl
  · exact empty_subset _

lemma source_mass (w : Finset (V n)) (hA : ∀ x, (A x).card ≤ K) (τ : ℝ) (k : ℕ) :
    ∑ r, ((source w A τ k r).card : ℝ) ≤ ((K:ℝ)+1)^k * w.card := by
  refine le_trans (sum_le_sum fun r _ ↦ ?_) (pool_mass w hA k)
  exact_mod_cast card_le_card (source_sub w A τ k r)

lemma seen_sq (hC : ∀ z, (C z).card ≤ K) (j k : ℕ) :
    ∑ r, ∑ z, coinWeight j z * (seen C k r z)^2 ≤ ((K:ℝ)+1)^k := by
  rw [sum_comm]
  calc
    _ ≤ ∑ z : Atom n, coinWeight j z * ((K:ℝ)+1)^k := by
      refine sum_le_sum fun z _ ↦ ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (coin_nonneg _ _)
      simpa only [seen, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using labels_mass (hC z) k
    _ = _ := by rw [← sum_mul, coin_sum, one_mul]

private lemma union_bound (w : Finset (V n)) (A : V n → Finset (Fin n))
    (C : Atom n → Finset (Fin n)) (τ : ℝ) (k : ℕ) (z : Atom n) :
    (if rareCommon w A C τ k z then (1:ℝ) else 0) ≤
      ∑ r, if z.2 ∈ source w A τ k r then seen C k r z else 0 := by
  let d (r : Finset (Fin n)) := if z.2 ∈ source w A τ k r then seen C k r z else 0
  have hn (r) (_ : r ∈ univ) : 0 ≤ d r := by unfold d seen; split_ifs <;> norm_num
  split
  · next h =>
      obtain ⟨r, hr, hx, hsmall⟩ := h
      have hd : d r = 1 := by
        simp only [d, source, if_pos hsmall, pool, if_pos (mem_labels.mp hr).2, if_pos hx,
          seen, if_pos hr]
      exact hd.ge.trans (single_le_sum hn (mem_univ r))
  · exact sum_nonneg hn

lemma mixed (hw : w.Nonempty) (A : V n → Finset (Fin n))
    (hvis : ∀ s x y, (∀ i ∉ s, x i = y i) → C (s,x) = C (s,y)) (τ : ℝ) (j k : ℕ) :
    ((w.card:ℝ) / 2^n) *
        (∑ z, joint w j z * (if rareCommon w A C τ k z then (1:ℝ) else 0)) ≤
      ∑ r, ∑ z, coinWeight j z * sliceG (source w A τ k r) ∅ z * seen C k r z := by
  calc
    _ ≤ ((w.card:ℝ) / 2^n) * (∑ z, joint w j z *
        ∑ r, if z.2 ∈ source w A τ k r then seen C k r z else 0) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (union_bound w A C τ k z) (joint_nonneg _ _ _)) (by positivity)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← mul_sum]
      refine slice_mass hw (fun x hx ↦ (mem_pool.mp (source_sub w A τ k r hx)).1)
        j ∅ (seen C k r) ?_
      intro s x y hxy
      rw [sdiff_empty] at hxy
      rw [seen, seen, hvis s x y hxy]

/-- Cauchy–Schwarz over atoms, then over labels. -/
lemma cauchy {R : Type*} [Fintype R] (j : ℕ) (g d : R → Atom n → ℝ) :
    (∑ r, ∑ z, coinWeight j z * g r z * d r z)^2 ≤
      (∑ r, ∑ z, coinWeight j z * (g r z)^2) * ∑ r, ∑ z, coinWeight j z * (d r z)^2 := by
  have hn (f : R → Atom n → ℝ) (r : R) (_ : r ∈ univ) :
      0 ≤ ∑ z, coinWeight j z * (f r z)^2 :=
    sum_nonneg fun z _ ↦ mul_nonneg (coin_nonneg _ _) (sq_nonneg _)
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (hn g) (hn d) fun r _ ↦ ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun z _ ↦ mul_nonneg (coin_nonneg _ _) (sq_nonneg _))
    (fun z _ ↦ mul_nonneg (coin_nonneg _ _) (sq_nonneg _)) fun z _ ↦ ?_
  exact le_of_eq (by ring)

end Rare
end P358.SparseDyadic
end
