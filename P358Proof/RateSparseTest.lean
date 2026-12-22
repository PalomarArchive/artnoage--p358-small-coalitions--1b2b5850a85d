module

public import P358Proof.RateSparseTestDefs

@[expose] public section


/-!
# Comparing the product-law tests

Within a fixed observation and a fixed assignment on the label's voter set,
the remaining coordinates have a product law. Its quadratic moment against
the uniform law bounds the tilted indicator of the label's event.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset Real P358.SparseEntropy
open scoped Classical

variable {n : ℕ} {R : Type*} {w : Finset (V n)} {s d : Finset (Fin n)} {x y : V n}

private lemma cell_prod_sum (s : Finset (Fin n)) (x : V n) (p : Fin n → Bool → ℝ) :
    ∑ y ∈ cell univ s x, ∏ i ∈ s, p i (y i) = ∏ i ∈ s, (p i true + p i false) := by
  let q (i : Fin n) (b : Bool) := if i ∈ s then p i b else if b = x i then 1 else 0
  calc
    _ = ∑ y : V n, ∏ i, q i (y i) := by
      rw [cell, sum_filter]
      refine sum_congr rfl fun y _ ↦ ?_
      split
      · rename_i h
        exact prod_subset_one_on_sdiff (subset_univ s)
          (fun i hi ↦ by
            have hi' := (mem_sdiff.mp hi).2
            simp [q, hi', h i hi'])
          (fun i hi ↦ by simp [q, hi])
      · rename_i h
        push Not at h
        obtain ⟨i, hi, hne⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [q, hi, hne])).symm
    _ = ∏ i, ∑ b, q i b := (Fintype.prod_sum q).symm
    _ = _ := by
      symm
      refine prod_subset_one_on_sdiff (subset_univ s) ?_ ?_
      · intro i hi
        have hi' := (mem_sdiff.mp hi).2
        simp [q, hi']
      · intro i hi
        simp [q, hi]

private lemma cover_sum (s : Finset (Fin n)) (f : V n → ℝ) :
    ∑ x, ∑ y ∈ cell univ s x, f y = 2 ^ s.card * ∑ y, f y := by
  have hc (y : V n) : ((cell univ s y).card : ℝ) = 2 ^ s.card := by
    simpa [one_add_one_eq_two] using cell_prod_sum s y (fun _ _ ↦ 1)
  simp only [cell, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  have h (x : V n) : (∀ i ∉ s, y i = x i) ↔ ∀ i ∉ s, x i = y i :=
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← hc y]
  congr 3
  ext x
  simp [mem_cell]

private lemma cell_congr_at (w : Finset (V n)) (h : ∀ i ∉ s, y i = x i) :
    cell w s y = cell w s x := by
  ext u
  rw [mem_cell, mem_cell]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [h i hi]

private def probBit (w : Finset (V n)) (s : Finset (Fin n)) (x : V n)
    (i : Fin n) (b : Bool) : ℝ :=
  ((cell w s x).filter (fun u ↦ u i = b)).card / count w s x

private lemma probBit_sum (hc : count w s x ≠ 0) (i : Fin n) :
    probBit w s x i true + probBit w s x i false = 1 := by
  have h := card_filter_add_card_filter_not (s := cell w s x) (fun u ↦ u i = true)
  simp only [Bool.not_eq_true] at h
  rw [probBit, probBit, ← add_div, ← Nat.cast_add, h]
  exact div_self hc

private lemma probBit_sub (w : Finset (V n)) {i : Fin n} (hi : i ∈ s) (x : V n) :
    probBit w s x i true - probBit w s x i false = bias w s x i := by
  rw [bias, insert_eq_of_mem hi, probBit, probBit, ← sub_div]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (fun u : V n ↦ u i = true)]
  have hp (u) (hu : u ∈ (cell w s x).filter (fun u ↦ u i = true)) :
      (if u i then (1 : ℝ) else -1) = 1 := if_pos (mem_filter.mp hu).2
  have hn (u) (hu : u ∈ (cell w s x).filter (fun u ↦ ¬ u i = true)) :
      (if u i then (1 : ℝ) else -1) = -1 := if_neg (mem_filter.mp hu).2
  rw [sum_congr rfl hp, sum_congr rfl hn, sum_const, sum_const]
  simp [sub_eq_add_neg]

private lemma probBit_eq (w : Finset (V n)) (h : ∀ i ∉ s, y i = x i) (i : Fin n) :
    count w (s.erase i) y / count w s y = probBit w s x i (y i) := by
  have hf : cell w (s.erase i) y = (cell w s x).filter (fun u ↦ u i = y i) := by
    rw [← cell_congr_at w h]
    ext u
    rw [mem_filter, mem_cell, mem_cell]
    constructor
    · rintro ⟨hu, he⟩
      exact ⟨⟨hu, fun j hj ↦ he j (fun h' ↦ hj (mem_of_mem_erase h'))⟩,
        he i (notMem_erase i s)⟩
    · rintro ⟨⟨hu, he⟩, hui⟩
      refine ⟨hu, fun j hj ↦ ?_⟩
      by_cases hji : j = i
      · exact hji ▸ hui
      · exact he j (fun hj' ↦ hj (mem_erase.mpr ⟨hji, hj'⟩))
  unfold probBit count
  rw [hf, cell_congr_at w h]

private lemma probBit_norm (hc : count w s x ≠ 0) (d : Finset (Fin n)) :
    ∑ y ∈ cell univ d x, ∏ i ∈ d, probBit w s x i (y i) = 1 := by
  rw [cell_prod_sum d x (probBit w s x)]
  exact prod_eq_one (fun i _ ↦ probBit_sum hc i)

private lemma probBit_collision (hc : count w s x ≠ 0) (hd : d ⊆ s) :
    ∑ y ∈ cell univ d x, (∏ i ∈ d, probBit w s x i (y i)) ^ 2 / (1 / 2 ^ d.card) ≤
      exp (∑ i ∈ d, (bias w s x i) ^ 2) := by
  have he (i : Fin n) (hi : i ∈ d) :
      (probBit w s x i true ^ 2 + probBit w s x i false ^ 2) * 2 ≤
        exp ((bias w s x i) ^ 2) := by
    have hu := probBit_sum hc i
    have hv := probBit_sub w (hd hi) x
    apply le_trans _ (add_one_le_exp _)
    rw [← hv]
    nlinarith only [congrArg (fun z : ℝ ↦ z ^ 2) hu]
  rw [← sum_div, one_div, div_inv_eq_mul, exp_sum]
  simp_rw [← prod_pow]
  rw [cell_prod_sum d x (fun i b ↦ probBit w s x i b ^ 2), ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) he

/-- The factor left after removing the product of the marginals on d. -/
private def outerMass (w : Finset (V n)) (j : ℕ) (s d : Finset (Fin n)) (x : V n) : ℝ :=
  maskWeight ((1/2)^j) univ s / w.card * count w s x *
    ∏ i ∈ s \ d, probBit w s x i (x i)

private lemma outerMass_nonneg (w : Finset (V n)) (j : ℕ) (s d : Finset (Fin n)) (x : V n) :
    0 ≤ outerMass w j s d x := by
  refine mul_nonneg (mul_nonneg (div_nonneg ?_ (by positivity)) ?_) (prod_nonneg ?_)
  · refine prod_nonneg fun i _ ↦ ?_
    split
    · positivity
    · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  · unfold count
    positivity
  · intro i _
    unfold probBit count
    positivity

private lemma reference_split (w : Finset (V n)) (j : ℕ) (hd : d ⊆ s)
    (hy : y ∈ cell univ d x) :
    reference w j (s,y) = outerMass w j s d x * ∏ i ∈ d, probBit w s x i (y i) := by
  have he := (mem_cell.mp hy).2
  have hv : ∀ i ∉ s, y i = x i := fun i hi ↦ he i (fun hi' ↦ hi (hd hi'))
  have hc : count w s y = count w s x := congrArg (fun c ↦ (c.card : ℝ)) (cell_congr_at w hv)
  have interim : (∏ i ∈ s, count w (s.erase i) y / count w s y) =
      (∏ i ∈ s \ d, probBit w s x i (x i)) * ∏ i ∈ d, probBit w s x i (y i) := by
    simp_rw [probBit_eq w hv]
    rw [← prod_sdiff hd]
    congr 1
    exact prod_congr rfl fun i hi ↦ congrArg _ (he i (mem_sdiff.mp hi).2)
  unfold reference outerMass
  rw [interim, hc, ← mul_assoc]

private lemma reference_cell (w : Finset (V n)) (j : ℕ) (hd : d ⊆ s) (x : V n) :
    ∑ y ∈ cell univ d x, reference w j (s,y) = outerMass w j s d x := by
  rw [sum_congr rfl (fun _ hy ↦ reference_split w j hd hy), ← mul_sum]
  by_cases hc : count w s x = 0
  · simp [outerMass, hc]
  · rw [probBit_norm hc d, mul_one]

private lemma filter_cell (g : Finset (V n)) (s : Finset (Fin n)) (x : V n) :
    (cell univ s x).filter (fun y ↦ y ∈ g) = cell g s x := by
  ext y
  simp [mem_cell, and_comm]

/-- Replacing the hidden law by the product of its marginals preserves the total mass. -/
theorem reference_sum (hw : w.Nonempty) (j : ℕ) : ∑ z, reference w j z = 1 := by
  rw [← joint_sum hw j, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ ↦ ?_
  apply mul_left_cancel₀ (show (2 : ℝ) ^ s.card ≠ 0 by positivity)
  rw [← cover_sum s, ← cover_sum s]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [reference_cell w j (Subset.refl s) x]
  simp only [joint, ← sum_filter, filter_cell, sum_const, nsmul_eq_mul, outerMass,
    Finset.sdiff_self, prod_empty, mul_one, count]
  exact mul_comm _ _

private lemma probBit_slice (hc : count w s x ≠ 0) (hd : d ⊆ s) (g : Finset (V n)) :
    ∑ y ∈ cell g d x, (∏ i ∈ d, probBit w s x i (y i)) *
      exp ((-log (count g d x / 2 ^ d.card) - ∑ i ∈ d, (bias w s x i) ^ 2) / 2) ≤ 1 := by
  by_cases hg : (cell g d x).Nonempty
  · have hg' : 0 < count g d x := by
      unfold count
      exact_mod_cast card_pos.mpr hg
    let U (_ : V n) : ℝ := 1 / 2 ^ d.card
    let Q (y : V n) : ℝ :=
      if y ∈ cell univ d x then ∏ i ∈ d, probBit w s x i (y i) else 0
    have hu (y : V n) : 0 < U y := by unfold U; positivity
    have hz : ∑ y ∈ cell g d x, U y = count g d x / 2 ^ d.card := by
      simp [U, count, div_eq_mul_inv]
    have hpos : 0 < ∑ y ∈ cell g d x, U y := by rw [hz]; positivity
    have hb : ∑ y, Q y ^ 2 / U y ≤ exp (∑ i ∈ d, (bias w s x i) ^ 2) := by
      have hh : ∑ y, Q y ^ 2 / U y = ∑ y ∈ cell univ d x, Q y ^ 2 / U y := by
        symm
        exact sum_subset (subset_univ _) fun y _ hy ↦ by simp [Q, hy]
      rw [hh]
      refine le_trans (le_of_eq ?_) (probBit_collision hc hd)
      exact sum_congr rfl fun y hy ↦ by simp [Q, hy, U]
    have ht := slice_test (cell g d x) hu hpos hb
    rw [hz] at ht
    refine le_trans (le_of_eq ?_) ht
    refine sum_congr rfl fun y hy ↦ ?_
    have hy' : y ∈ cell univ d x := mem_cell.mpr ⟨mem_univ _, (mem_cell.mp hy).2⟩
    rw [show Q y = _ from if_pos hy']
  · simp [not_nonempty_iff_eq_empty.mp hg]

private lemma labelTest_cell (w : Finset (V n)) (j : ℕ) (g : R → Finset (V n))
    (T : R → Finset (Fin n)) (available : R → Atom n → Prop)
    (hvis : ∀ r (s : Finset (Fin n)) (x y : V n), (∀ i ∉ s, x i = y i) →
      (available r (s,x) ↔ available r (s,y))) (r : R) (s : Finset (Fin n)) (x : V n) :
    ∑ y ∈ cell univ (s \ T r) x, reference w j (s,y) * labelTest w g T available r (s,y) ≤
      ∑ y ∈ cell univ (s \ T r) x, reference w j (s,y) *
        (if available r (s,y) then 1 else 0) := by
  let d := s \ T r
  have hd : d ⊆ s := sdiff_subset
  have hv (y : V n) (hy : y ∈ cell univ d x) : available r (s,y) ↔ available r (s,x) :=
    hvis r s y x fun i hi ↦ (mem_cell.mp hy).2 i (fun hi' ↦ hi (hd hi'))
  by_cases ha : available r (s,x)
  · let c := exp ((-log (sliceG (g r) (T r) (s,x)) - biasCost w (T r) (s,x)) / 2)
    have hl : ∑ y ∈ cell univ d x, reference w j (s,y) * labelTest w g T available r (s,y) =
        outerMass w j s d x * ∑ y ∈ cell (g r) d x, (∏ i ∈ d, probBit w s x i (y i)) * c := by
      rw [← filter_cell (g r), mul_sum, sum_filter]
      refine sum_congr rfl fun y hy ↦ ?_
      have hs := (mem_cell.mp hy).2
      have hg : sliceG (g r) (T r) (s,y) = sliceG (g r) (T r) (s,x) := by
        unfold sliceG count
        rw [cell_congr_at (g r) hs]
      have hb : biasCost w (T r) (s,y) = biasCost w (T r) (s,x) := by
        refine sum_congr rfl fun i hi ↦ ?_
        have he : ∀ k ∉ s, y k = x k := fun k hk ↦ hs k (fun h ↦ hk (hd h))
        change bias w s y i ^ 2 = bias w s x i ^ 2
        unfold bias count
        rw [insert_eq_of_mem (hd hi), cell_congr_at w he]
      rw [reference_split w j hd hy, labelTest, hg, hb]
      by_cases hy' : y ∈ g r
      · rw [if_pos ⟨(hv y hy).mpr ha, hy'⟩, if_pos hy', mul_assoc]
      · simp [hy']
    have hr : ∑ y ∈ cell univ d x, reference w j (s,y) *
        (if available r (s,y) then 1 else 0) = outerMass w j s d x := by
      rw [← reference_cell w j hd x]
      exact sum_congr rfl fun y hy ↦ by rw [if_pos ((hv y hy).mpr ha), mul_one]
    rw [hl, hr]
    by_cases hc : count w s x = 0
    · simp [outerMass, hc]
    · exact mul_le_of_le_one_right (outerMass_nonneg w j s d x) (probBit_slice hc hd (g r))
  · refine sum_le_sum fun y hy ↦ ?_
    have ha' := mt (hv y hy).mp ha
    simp [labelTest, ha']

/-- The expected test sum depends only on the number of labels available to an
observation. No bound on the number of distinct labels across observations is needed. -/
theorem reference_labelTest [Fintype R] (hw : w.Nonempty) (j : ℕ) (g : R → Finset (V n))
    (T : R → Finset (Fin n)) (available : R → Atom n → Prop) {M : ℝ}
    (hvis : ∀ r (s : Finset (Fin n)) (x y : V n), (∀ i ∉ s, x i = y i) →
      (available r (s,x) ↔ available r (s,y)))
    (hm : ∀ z, (∑ r, if available r z then (1 : ℝ) else 0) ≤ M) :
    ∑ r, ∑ z, reference w j z * labelTest w g T available r z ≤ M := by
  calc
    _ ≤ ∑ r, ∑ z, reference w j z * (if available r z then 1 else 0) := by
      refine sum_le_sum fun r _ ↦ ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_le_sum fun s _ ↦ ?_
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ (s \ T r).card by positivity)
      rw [← cover_sum (s \ T r), ← cover_sum (s \ T r)]
      exact sum_le_sum fun x _ ↦ labelTest_cell w j g T available hvis r s x
    _ ≤ ∑ z, reference w j z * M := by
      rw [sum_comm]
      refine sum_le_sum fun z _ ↦ ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hm z) (reference_nonneg w j z)
    _ = M := by rw [← sum_mul, reference_sum hw, one_mul]

end P358.SparseDyadic
end
