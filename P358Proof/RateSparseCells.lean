module

public import P358Proof.RateSparseCore
public import P358Proof.RateSparseTestDefs

@[expose] public section


/-! Averaging over cells, with the full ballot retained in each atom. -/
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}

def coinWeight {n : ℕ} (j : ℕ) (z : Atom n) : ℝ :=
  maskWeight ((1/2)^j) univ z.1 / (2:ℝ)^n

lemma coin_nonneg (j : ℕ) (z : Atom n) : 0 ≤ coinWeight j z := by
  refine div_nonneg (prod_nonneg fun i _ ↦ ?_) (by positivity)
  split
  · positivity
  · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

lemma coin_sum (j : ℕ) : ∑ z : Atom n, coinWeight j z = 1 := by
  have hw : (univ : Finset (V n)).Nonempty := univ_nonempty
  have hc : (univ : Finset (V n)).card = 2^n := by simp [V]
  simpa only [joint, mem_univ, if_true, hc, Nat.cast_pow, Nat.cast_ofNat, coinWeight] using
    (joint_sum hw j)

lemma all_cells_size (s : Finset (Fin n)) (x : V n) :
    (cell univ s x).card = 2 ^ s.card := by
  let L : Fin n → Finset Bool := fun i ↦ if i ∈ s then univ else {x i}
  have he : cell univ s x = Fintype.piFinset L := by
    ext y
    rw [mem_cell, Fintype.mem_piFinset, and_iff_right (mem_univ _)]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ s <;> simp [L,hi]
  rw [he,Fintype.card_piFinset]
  have hc (i : Fin n) : (L i).card = if i ∈ s then 2 else 1 := by
    by_cases hi : i ∈ s <;> simp [L,hi]
  simp_rw [hc]
  rw [← prod_filter]
  simp

lemma count_eq_visible {s : Finset (Fin n)} {x y : V n} (g : Finset (V n))
    (h : ∀ i ∉ s, x i = y i) : count g s x = count g s y := by
  have he : cell g s x = cell g s y := by
    ext a
    rw [mem_cell, mem_cell]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [h i hi]
  rw [count,count,he]

private theorem mean_over_cells (s : Finset (Fin n)) (g : Finset (V n))
    (d : V n → ℝ) (hd : ∀ x y, (∀ i ∉ s, x i = y i) → d x = d y) :
    ∑ x, count g s x / (2:ℝ)^s.card * d x = ∑ x ∈ g, d x := by
  calc
    _ = ∑ x, ∑ _y ∈ cell g s x, d x / (2:ℝ)^s.card := by
      simp only [sum_const, nsmul_eq_mul, count]
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ y ∈ g, ∑ x ∈ cell univ s y, d x / (2:ℝ)^s.card := by
      simp only [cell,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
      split <;> split
      · rfl
      · next h h' => exact (h' fun i hi ↦ (h i hi).symm).elim
      · next h h' => exact (h fun i hi ↦ (h' i hi).symm).elim
      · rfl
    _ = _ := by
      apply sum_congr rfl
      intro y _
      calc
        _ = ∑ _x ∈ cell univ s y, d y / (2:ℝ)^s.card := by
          exact sum_congr rfl fun x hx ↦ by rw [hd x y (mem_cell.mp hx).2]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, all_cells_size, Nat.cast_pow, Nat.cast_ofNat]
          field_simp

theorem slice_mass {g w : Finset (V n)} (hw : w.Nonempty) (hg : g ⊆ w)
    (j : ℕ) (T : Finset (Fin n)) (d : Atom n → ℝ)
    (hd : ∀ s x y, (∀ i ∉ s \ T, x i = y i) → d (s,x) = d (s,y)) :
    ((w.card:ℝ) / 2^n) * (∑ z, joint w j z * (if z.2 ∈ g then d z else 0)) =
    ∑ z, coinWeight j z * sliceG g T z * d z := by
  have hw' : 0 < (w.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  let c := maskWeight ((1/2)^j) univ s / (2:ℝ)^n
  calc
    _ = c * ∑ x ∈ g, d (s,x) := by
      have he : (∑ x, joint w j (s,x) * (if x ∈ g then d (s,x) else 0)) =
          ∑ x ∈ g, joint w j (s,x) * (if x ∈ g then d (s,x) else 0) := by
        exact (sum_subset (subset_univ g) fun x _ hx ↦ by simp [hx]).symm
      rw [he, mul_sum, mul_sum]
      apply sum_congr rfl
      intro x hx
      simp only [joint, if_pos hx, if_pos (hg hx)]
      unfold c
      field_simp
    _ = _ := by
      rw [← mean_over_cells (s \ T) g (fun x ↦ d (s,x)) (hd s), mul_sum]
      exact sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

end P358.SparseDyadic
end
