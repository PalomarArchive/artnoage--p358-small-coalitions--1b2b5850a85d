module

public import Mathlib

@[expose] public section


/-!
# A finite form of the dyadic entropy bound in SparseCoalitions.md (16)

The argument applies to a normalized set function with diminishing returns.
For hidden coordinates s, the intended D s is the mean information still missing.
The identification with information on the cube is a separate step.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset

variable {ι : Type*} [DecidableEq ι] {D : Finset ι → ℝ}

/-- Insertion of a hidden coordinate contributes less when more are already hidden. -/
def Diminishing (D : Finset ι → ℝ) : Prop :=
  ∀ s t : Finset ι, s ⊆ t → ∀ i : ι, D (insert i t) - D t ≤ D (insert i s) - D s

/-- Residual value after subtracting the individual deletion increments. -/
def gap (D : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  D s - ∑ i ∈ s, (D s - D (s.erase i))

/-- Mean over the hidden set left by j independent rounds of fair thinning. -/
def level (D : Finset ι → ℝ) : ℕ → Finset ι → ℝ
  | 0, s => D s
  | j + 1, s => (∑ t ∈ s.powerset, level D j t) / (s.powerset.card : ℝ)

omit [DecidableEq ι] in
private lemma card_pos_real (s : Finset ι) : (0 : ℝ) < s.powerset.card := by
  exact_mod_cast card_pos.mpr (powerset_nonempty s)

private lemma add_many (hd : Diminishing D) (s t : Finset ι) :
    D (s ∪ t) - D t ≤ ∑ i ∈ s, (D (insert i t) - D t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [insert_union, sum_insert hi]
    linarith only [ih, hd t (s ∪ t) subset_union_right i]

private lemma pair_masks (D : Finset ι → ℝ) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    ∑ t ∈ s.powerset, (D (insert i t) - D t) =
      ∑ t ∈ s.powerset, (D t - D (t.erase i)) := by
  let flip (t : Finset ι) := if i ∈ t then t.erase i else insert i t
  have maps (t : Finset ι) (ht : t ∈ s.powerset) : flip t ∈ s.powerset := by
    rw [mem_powerset] at ht ⊢
    dsimp [flip]
    split
    · exact (erase_subset i t).trans ht
    · exact insert_subset hi ht
  have inv (t : Finset ι) : flip (flip t) = t := by
    by_cases h : i ∈ t
    · simp [flip, h, insert_erase h]
    · simp [flip, h, erase_insert h]
  refine sum_bij' (fun t _ ↦ flip t) (fun t _ ↦ flip t) maps maps
    (fun t _ ↦ inv t) (fun t _ ↦ inv t) ?_
  intro t _
  by_cases h : i ∈ t
  · simp [flip, h, insert_eq_of_mem h]
  · simp [flip, h, erase_insert h]

private lemma first_step (hd : Diminishing D) (s : Finset ι) :
    D s + level (gap D) 1 s ≤ 2 * level D 1 s := by
  have hsum : ∑ t ∈ s.powerset, (D s - D t) ≤
      ∑ t ∈ s.powerset, ∑ i ∈ t, (D t - D (t.erase i)) := by
    calc
      _ ≤ ∑ t ∈ s.powerset, ∑ i ∈ s, (D (insert i t) - D t) := by
        refine sum_le_sum fun t ht ↦ ?_
        simpa only [union_eq_left.mpr (mem_powerset.mp ht)] using add_many hd s t
      _ = ∑ t ∈ s.powerset, ∑ i ∈ s, (D t - D (t.erase i)) := by
        rw [sum_comm, sum_comm (s := s.powerset)]
        exact sum_congr rfl fun _ hi ↦ pair_masks D s hi
      _ = _ := by
        refine sum_congr rfl fun t ht ↦ (sum_subset (mem_powerset.mp ht) ?_).symm
        intro i _ hi
        rw [erase_eq_of_notMem hi, sub_self]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  simp only [level, gap]
  rw [sum_sub_distrib]
  have hpos := card_pos_real s
  field_simp
  linarith only [hsum]

/-- The mean gap at a finer scale is controlled by one difference of mean values. -/
theorem step (hd : Diminishing D) (j : ℕ) (s : Finset ι) :
    level D j s + level (gap D) (j+1) s ≤ 2 * level D (j+1) s := by
  induction j generalizing s with
  | zero => exact first_step hd s
  | succ j ih =>
    have h := sum_le_sum (s := s.powerset) fun t _ ↦ ih t
    rw [sum_add_distrib, ← mul_sum] at h
    change (∑ t ∈ s.powerset, level D j t) / (s.powerset.card : ℝ) +
      (∑ t ∈ s.powerset, level (gap D) (j+1) t) / (s.powerset.card : ℝ) ≤
      2 * ((∑ t ∈ s.powerset, level D (j+1) t) / (s.powerset.card : ℝ))
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (card_pos_real s).le

private lemma pair_complements (w : ι → ℝ) (s : Finset ι) :
    2 * ∑ t ∈ s.powerset, ∑ i ∈ t, w i = (s.powerset.card : ℝ) * ∑ i ∈ s, w i := by
  have maps (t : Finset ι) (_ : t ∈ s.powerset) : s \ t ∈ s.powerset :=
    mem_powerset.mpr sdiff_subset
  have inv (t : Finset ι) (ht : t ∈ s.powerset) : s \ (s \ t) = t :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  have eq : ∑ t ∈ s.powerset, ∑ i ∈ t, w i =
      ∑ t ∈ s.powerset, ∑ i ∈ s \ t, w i := by
    refine sum_bij' (fun t _ ↦ s \ t) (fun t _ ↦ s \ t) maps maps inv inv ?_
    intro t ht
    rw [inv t ht]
  rw [two_mul]
  conv_lhs => lhs; rw [eq]
  rw [← sum_add_distrib]
  have h : ∀ t ∈ s.powerset, (∑ i ∈ s \ t, w i) + ∑ i ∈ t, w i = ∑ i ∈ s, w i :=
    fun _ ht ↦ sum_sdiff (mem_powerset.mp ht)
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

/-- Scaled residual value is bounded by the total singleton cost. -/
theorem terminal (hd : Diminishing D) (h0 : D ∅ = 0) (j : ℕ) (s : Finset ι) :
    2 ^ j * level D j s ≤ ∑ i ∈ s, D {i} := by
  induction j generalizing s with
  | zero => simpa [level, h0] using add_many hd s ∅
  | succ j ih =>
    have h := sum_le_sum (s := s.powerset) fun t _ ↦ ih t
    rw [← mul_sum] at h
    rw [level, pow_succ', ← mul_div_assoc, div_le_iff₀ (card_pos_real s)]
    linarith only [h, pair_complements (fun i ↦ D {i}) s]

/-- Telescoping over all fair thinning rounds gives twice the excess singleton cost. -/
theorem dyadic_gap (hd : Diminishing D) (h0 : D ∅ = 0) (J : ℕ) (s : Finset ι) :
    ∑ j ∈ range J, 2 ^ (j+1) * level (gap D) (j+1) s ≤
      2 * ((∑ i ∈ s, D {i}) - D s) := by
  let f (j : ℕ) := 2 ^ j * level D j s
  calc
    _ ≤ ∑ j ∈ range J, 2 * (f (j+1) - f j) := by
      refine sum_le_sum fun j _ ↦ ?_
      have h := mul_le_mul_of_nonneg_left (step hd j s) (by positivity : (0:ℝ) ≤ 2^(j+1))
      dsimp only [f]
      rw [pow_succ] at h ⊢
      linarith only [h]
    _ = 2 * (f J - f 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ _ := by
      have hz : f 0 = D s := by simp [f, level]
      rw [hz]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub (terminal hd h0 J s) (le_refl (D s))) (by norm_num)

end P358.SparseDyadic
end
