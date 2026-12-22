module

public import P358Proof.RateSparseBiasCore

@[expose] public section


/-!
# Projection onto the visible votes

A prediction has the same weighted sum as the actual sign against every function
of the visible votes. This gives both the nested square identity and the absolute
bound in SparseCoalitions.md (5), without monotonicity.
-/

noncomputable section
namespace P358.SparseDyadic.Bias
open Finset
open scoped Classical

variable {n : ℕ} {w : Finset (V n)} {s t : Finset (Fin n)} {x y : V n}

private lemma cell_agree (hst : s ⊆ t) (hx : x ∈ cell w s y) :
    cell w t x = cell w t y := by
  ext z
  rw [mem_cell, mem_cell]
  have hxy := (mem_cell.mp hx).2
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦
    by rw [hxy j (fun h ↦ hj (hst h))]

lemma bias_agree (i : Fin n) (hst : s ⊆ t) (hx : x ∈ cell w (insert i s) y) :
    bias w t x i = bias w t y i := by
  rw [bias, bias, count, count, cell_agree (insert_subset_insert i hst) hx]

private lemma swap {ι : Type*} (w : Finset (ι → Bool)) (s : Finset ι)
    (f : (ι → Bool) → (ι → Bool) → ℝ) :
    ∑ x ∈ w, ∑ y ∈ cell w s x, f x y = ∑ y ∈ w, ∑ x ∈ cell w s y, f x y := by
  simp only [cell, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  exact if_congr (forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm) rfl rfl

private lemma projection (i : Fin n) (f : V n → ℝ)
    (hf : ∀ x y, x ∈ cell w (insert i s) y → f x = f y) :
    ∑ x ∈ w, bias w s x i * f x =
      ∑ x ∈ w, (if x i then (1:ℝ) else -1) * f x := by
  let t := insert i s
  let sign (x : V n) := if x i then (1:ℝ) else -1
  calc
    _ = ∑ x ∈ w, ∑ y ∈ cell w t x, sign y / count w t x * f x := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_mul, ← sum_div]
      rfl
    _ = ∑ y ∈ w, ∑ x ∈ cell w t y, sign y / count w t x * f x := swap w t _
    _ = _ := by
      refine sum_congr rfl fun y hy ↦ ?_
      have he (x) (hx : x ∈ cell w t y) :
          sign y / count w t x * f x = sign y / count w t y * f y := by
        rw [hf x y hx, count, count, cell_agree (Subset.rfl) hx]
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul, ← mul_assoc]
      have h := mul_div_cancel₀ (sign y) (count_pos t hy).ne'
      exact congrArg (fun z ↦ z * f y) h

lemma nested_projection (w : Finset (V n)) (i : Fin n) (hst : s ⊆ t) :
    ∑ x ∈ w, bias w s x i * bias w t x i = ∑ x ∈ w, (bias w t x i)^2 := by
  simp only [sq]
  exact (projection (w := w) (s := s) i (fun x ↦ bias w t x i)
    (fun _ _ hx ↦ bias_agree i hst hx)).trans
    (projection (w := w) (s := t) i (fun x ↦ bias w t x i)
      (fun _ _ hx ↦ bias_agree i Subset.rfl hx)).symm

lemma nested_difference (w : Finset (V n)) (i : Fin n) (hst : s ⊆ t) :
    ∑ x ∈ w, (bias w s x i - bias w t x i)^2 =
      (∑ x ∈ w, (bias w s x i)^2) - ∑ x ∈ w, (bias w t x i)^2 := by
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, nested_projection w i hst]
  ring

lemma abs_bound (s : Finset (Fin n)) (hx : x ∈ w) (i : Fin n) :
    |bias w s x i| ≤ 1 := by
  rw [bias, abs_div, abs_of_pos (count_pos _ hx), div_le_iff₀ (count_pos _ hx), one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (y : V n) : |if y i then (1:ℝ) else -1| = 1 := by split <;> norm_num
  simp only [h, sum_const, nsmul_eq_mul, mul_one, count, le_refl]

private lemma same_end {i : Fin n} {a b : V n} (ha : a ∈ cell w {i} x)
    (hb : b ∈ cell w {i} x) (h : a i = b i) : a = b := by
  funext j
  by_cases hj : j = i
  · exact hj ▸ h
  · have hn : j ∉ ({i} : Finset (Fin n)) := by simp [hj]
    exact ((mem_cell.mp ha).2 j hn).trans ((mem_cell.mp hb).2 j hn).symm

private lemma initial (hx : x ∈ w) (i : Fin n) :
    |bias w ∅ x i| = if (cell w {i} x).card = 1 then 1 else 0 := by
  by_cases hu : (cell w {i} x).card = 1
  · obtain ⟨y, hy⟩ := card_eq_one.mp hu
    cases h : y i <;> simp [bias, count, hy, h]
  · have hl := card_pos.mpr (show (cell w {i} x).Nonempty from
      ⟨x, mem_cell.mpr ⟨hx, fun _ _ ↦ rfl⟩⟩)
    have ht : (cell w {i} x).card ≤ 2 := by
      have hh := card_le_card_of_injOn (s := cell w {i} x) (t := (univ : Finset Bool))
        (fun z ↦ z i) (fun _ _ ↦ mem_univ _) (fun _ ha _ hb hab ↦ same_end ha hb hab)
      simpa using hh
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (show (cell w {i} x).card = 2 by omega)
    have hne : a i ≠ b i := fun h ↦ hab (same_end (by rw [he]; simp) (by rw [he]; simp) h)
    rw [if_neg hu]
    cases ha : a i <;> cases hb : b i <;> simp [bias, he, hab, ha, hb] at hne ⊢

lemma abs_sum_le_unique (w : Finset (V n)) (s : Finset (Fin n)) (i : Fin n) :
    (∑ x ∈ w, |bias w s x i|) / w.card ≤ uniqueRate w i := by
  let f (x : V n) : ℝ := if bias w s x i < 0 then -1 else 1
  have hf {u : Finset (Fin n)} (hu : u ⊆ s) (x y) (hx : x ∈ cell w (insert i u) y) :
      f x = f y := by unfold f; rw [bias_agree i hu hx]
  have he (x : V n) : |bias w s x i| = bias w s x i * f x := by
    unfold f
    split
    · rename_i h; rw [abs_of_neg h]; ring
    · rename_i h; rw [abs_of_nonneg (le_of_not_gt h)]; ring
  have h := (projection i f (hf Subset.rfl)).trans
    (projection i f (hf (empty_subset _))).symm
  have hl (x : V n) (_ : x ∈ w) : bias w ∅ x i * f x ≤ |bias w ∅ x i| := by
    unfold f
    split
    · simpa only [mul_neg, mul_one] using neg_le_abs (bias w ∅ x i)
    · simpa only [mul_one] using le_abs_self (bias w ∅ x i)
  have hc := sum_le_sum hl
  rw [sum_congr rfl (fun x hx ↦ initial hx i), ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hc
  simp_rw [he]
  rw [h]
  exact div_le_div_of_nonneg_right hc (by positivity)

end P358.SparseDyadic.Bias
end
