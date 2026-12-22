module

public import P358Proof.RateSparseTruncDefs

@[expose] public section


/-!
# Cost of covering the intersection of two prediction lists

A fallback label is charged on truncation or failure of coverage. On all other
ballots the remaining squared bias is controlled by small predictions and by
the difference between the two predictions.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset
open scoped Classical

variable {n : ℕ} {η a B E F₀ F : ℝ} {K : ℕ}

private lemma threshold_card (s : Finset (Fin n)) (f : Fin n → ℝ) (u : ℝ) :
    ((s.filter fun i ↦ u ≤ |f i|).card : ℝ) * u ≤ ∑ i, |f i| := by
  let L := s.filter fun i ↦ u ≤ |f i|
  calc
    _ = ∑ _i ∈ L, u := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ L, |f i| := sum_le_sum fun _ hi ↦ (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _

private lemma trunc_point (w : Finset (V n)) (j : ℕ) (hη : 0 < η) (K : ℕ) (z : Atom n) :
    (if trunc w j η K z then (1 : ℝ) else 0) * (η * K) ≤
      2 * (∑ i, |bar w j z.2 i|) + ∑ i, |bias w z.1 z.2 i| := by
  split
  · rename_i h
    rw [one_mul]
    rcases h with ha | hc
    · have h₁ : (K : ℝ) ≤ (rawA w j η z.2).card := by exact_mod_cast ha.le
      have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ η / 2 by positivity)
      have h₃ := h₂.trans (threshold_card univ (bar w j z.2) (η / 2))
      apply le_add_of_le_of_nonneg _ (by positivity)
      linarith only [h₃]
    · have h₁ : (K : ℝ) ≤ (rawC w η z).card := by exact_mod_cast hc.le
      have h₂ := mul_le_mul_of_nonneg_right h₁ hη.le
      rw [mul_comm η]
      exact le_add_of_nonneg_of_le (by positivity)
        (h₂.trans (threshold_card z.1 (bias w z.1 z.2) η))
  · rw [zero_mul]
    positivity

/-- Only the first moments of the two lists enter the truncation probability. -/
theorem trunc_prob_le (w : Finset (V n)) (j : ℕ) (hη : 0 < η) (hK : 0 < K)
    (hbias : ∑ z, joint w j z * ∑ i, |bias w z.1 z.2 i| ≤ B)
    (hbar : ∑ z, joint w j z * ∑ i, |bar w j z.2 i| ≤ B) :
    (∑ z, joint w j z * (if trunc w j η K z then 1 else 0)) ≤ 3 * B / (η * K) := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ 2 * (∑ z, joint w j z * ∑ i, |bar w j z.2 i|) +
        ∑ z, joint w j z * ∑ i, |bias w z.1 z.2 i| := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z _ ↦ ?_
      rw [mul_assoc, mul_left_comm (2 : ℝ), ← mul_add]
      exact mul_le_mul_of_nonneg_left (trunc_point w j hη K z) (joint_nonneg _ _ _)
    _ ≤ _ := by linarith only [hbias, hbar]

private lemma missed_bit {u v : ℝ} (hη : 0 < η) (h : η ≤ |u| → |v| < η / 2) :
    u ^ 2 ≤ η * |u| + 4 * (u - v) ^ 2 := by
  by_cases hu : η ≤ |u|
  · have hle : |u| ≤ 2 * |u - v| := by
      linarith only [hu, h hu, abs_sub_abs_le_abs_sub u v]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    linarith only [hh, mul_nonneg hη.le (abs_nonneg u)]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hu) (abs_nonneg _)

private lemma covered_cost (w : Finset (V n)) (j : ℕ) (hη : 0 < η)
    (z : Atom n) (ht : ¬trunc w j η K z) (T : Finset (Fin n))
    (hT : listA w j η K z.2 ∩ listC w η K z ⊆ T) :
    biasCost w T z ≤ η * (∑ i ∈ z.1, |bias w z.1 z.2 i|) +
      4 * ∑ i ∈ z.1, (bias w z.1 z.2 i - bar w j z.2 i) ^ 2 := by
  rw [listA, listC, if_neg (not_or.mp ht).1, if_neg (not_or.mp ht).2] at hT
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show z.1 \ T ⊆ z.1 from sdiff_subset)
    (fun _ _ _ ↦ by positivity))
  refine sum_le_sum fun i hi ↦ missed_bit hη fun hu ↦ ?_
  by_contra! h
  obtain ⟨his, hin⟩ := mem_sdiff.mp hi
  exact hin (hT (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, mem_filter.mpr ⟨his, hu⟩⟩))

private lemma weighted_add (p f g : Atom n → ℝ) :
    ∑ z, p z * (f z + g z) = (∑ z, p z * f z) + ∑ z, p z * g z := by
  simp only [mul_add, sum_add_distrib]

private lemma weighted_mul (p : Atom n → ℝ) (c : ℝ) (f : Atom n → ℝ) :
    ∑ z, p z * (c * f z) = c * ∑ z, p z * f z := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Covering the intersection or paying the fallback cost gives the mean cost
bound with a charge for the two exceptional events. -/
theorem trunc_cost_le (w : Finset (V n)) (j : ℕ) (hη : 0 < η) (hK : 0 < K) (ha : 0 ≤ a)
    (bad : Atom n → Prop) (cost : Atom n → ℝ)
    (hbias : ∑ z, joint w (j+1) z * ∑ i, |bias w z.1 z.2 i| ≤ B)
    (hbar : ∑ z, joint w (j+1) z * ∑ i, |bar w (j+1) z.2 i| ≤ B)
    (hhidden : ∑ z, joint w (j+1) z * ∑ i ∈ z.1, |bias w z.1 z.2 i| ≤ (1/2)^(j+1) * B)
    (hsq : ∑ z, joint w (j+1) z * ∑ i ∈ z.1,
        (bias w z.1 z.2 i - bar w (j+1) z.2 i)^2 ≤ 2 * (1/2)^(j+1) * (F - F₀))
    (hbad : (∑ z, joint w (j+1) z * (if bad z then 1 else 0)) ≤ E)
    (hcost : ∀ z, z.2 ∈ w →
      (cost z = a ∧ (trunc w (j+1) η K z ∨ bad z)) ∨
      (¬trunc w (j+1) η K z ∧ ∃ T : Finset (Fin n),
        listA w (j+1) η K z.2 ∩ listC w η K z ⊆ T ∧ cost z = biasCost w T z)) :
    ∑ z, joint w (j+1) z * cost z ≤ (1/2)^(j+1) * (8 * (F - F₀)) +
      ((1/2)^(j+1) * η * B + a * (3 * B / (η * K) + E)) := by
  have ht := trunc_prob_le w (j+1) hη hK hbias hbar
  calc
    _ ≤ ∑ z, joint w (j+1) z * ((η * (∑ i ∈ z.1, |bias w z.1 z.2 i|) +
          4 * ∑ i ∈ z.1, (bias w z.1 z.2 i - bar w (j+1) z.2 i)^2) +
          a * ((if trunc w (j+1) η K z then 1 else 0) + (if bad z then 1 else 0))) := by
      refine sum_le_sum fun z _ ↦ ?_
      by_cases hw : z.2 ∈ w
      · apply mul_le_mul_of_nonneg_left _ (joint_nonneg _ _ _)
        rcases hcost z hw with ⟨he,hex⟩ | ⟨hnt,T,hT,he⟩
        · rw [he]
          apply le_add_of_nonneg_of_le (by positivity)
          apply le_mul_of_one_le_right ha
          rcases hex with ht' | hb'
          · rw [if_pos ht']
            exact le_add_of_nonneg_right (by split <;> norm_num)
          · rw [if_pos hb']
            exact le_add_of_nonneg_left (by split <;> norm_num)
        · rw [he]
          apply le_add_of_le_of_nonneg (covered_cost w (j+1) hη z hnt T hT)
          exact mul_nonneg ha (add_nonneg (by split <;> norm_num) (by split <;> norm_num))
      · simp [joint, hw]
    _ ≤ η * ((1/2)^(j+1) * B) + 4 * (2 * (1/2)^(j+1) * (F - F₀)) +
        a * (3 * B / (η * K) + E) := by
      rw [weighted_add, weighted_add, weighted_mul, weighted_mul, weighted_mul, weighted_add]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hhidden hη.le)
        (mul_le_mul_of_nonneg_left hsq (by norm_num)))
        (mul_le_mul_of_nonneg_left (add_le_add ht hbad) ha)
    _ = _ := by ring

end P358.SparseDyadic
end
