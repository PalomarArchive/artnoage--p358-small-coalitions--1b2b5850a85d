module

public import P358Proof.RateSparseBiasMask
public import P358Proof.RateSparseBiasProjection

@[expose] public section


/-!
# Bounds for adaptive lists on the voting cube

These are the signed prediction estimates (5), (9) and the mask independence
used in (10) of SparseCoalitions.md. The scale j hides coordinates at rate 2⁻ʲ.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset Bias
open scoped Classical

variable {n : ℕ} {P : V n → Prop}

private lemma joint_swap (w : Finset (V n)) (j : ℕ) (f : Atom n → ℝ) :
    ∑ z, joint w j z * f z =
      avg ((1/2)^j) univ (fun s ↦ (∑ x ∈ w, f (s,x)) / w.card) := by
  rw [joint_eq, avg, avg, sum_div]
  exact sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _

/-- Revealing further votes can only increase the mean absolute prediction.
At full reveal it counts the unique winning completions. -/
theorem mean_abs_bias_le (hp : 0 < prob P) (j : ℕ) :
    ∑ z, joint (wins P) j z * ∑ i, |bias (wins P) z.1 z.2 i| ≤
      ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  rw [joint_swap, ← avg_const ((1/2)^j) (univ : Finset (Fin n))
    (∑ i, (prob (Winner P {i}) - prob P) / prob P)]
  refine avg_mono (by positivity) (half_le j) _ fun s ↦ ?_
  rw [sum_comm, sum_div]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← uniqueRate_eq_gain hp]
  exact abs_sum_le_unique (wins P) s i

theorem mean_abs_bar_le (hp : 0 < prob P) (j : ℕ) :
    ∑ z, joint (wins P) j z * ∑ i, |bar (wins P) j z.2 i| ≤
      ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  refine le_trans ?_ (mean_abs_bias_le hp j)
  rw [joint_eq, joint_eq]
  simp only [avg_const]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp_rw [avg_sum]
  refine sum_le_sum fun x _ ↦ sum_le_sum fun i _ ↦ ?_
  rw [bar_eq, avg, avg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (weight_nonneg (by positivity) (half_le j) _ _)]

theorem energy_le (hp : 0 < prob P) (j : ℕ) :
    energy (wins P) j ≤ ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  refine le_trans ?_ (mean_abs_bias_le hp j)
  rw [energy, joint_eq, joint_eq]
  refine div_le_div_of_nonneg_right (avg_mono (by positivity) (half_le j) _ fun s ↦ ?_)
    (by positivity)
  refine sum_le_sum fun x hx ↦ sum_le_sum fun i _ ↦ ?_
  change (bias (wins P) s x i)^2 ≤ |bias (wins P) s x i|
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_bound s hx i)

theorem hidden_abs_bias_le (hp : 0 < prob P) (j : ℕ) :
    ∑ z, joint (wins P) j z * ∑ i ∈ z.1, |bias (wins P) z.1 z.2 i| ≤
      (1/2)^j * ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  rw [hidden_joint _ _ (fun s x i ↦ |bias (wins P) s x i|) (by
    intro s x i
    simp only [bias, insert_idem])]
  exact mul_le_mul_of_nonneg_left (mean_abs_bias_le hp j) (by positivity)

private def total (w : Finset (V n)) (s : Finset (Fin n)) : ℝ :=
  ∑ x ∈ w, ∑ i, (bias w s x i)^2

private lemma total_diff (w : Finset (V n)) {s t : Finset (Fin n)} (hst : s ⊆ t) :
    (∑ x ∈ w, ∑ i, (bias w s x i - bias w t x i)^2) = total w s - total w t := by
  unfold total
  simp_rw [sum_comm (s := w) (t := univ), nested_difference w _ hst, sum_sub_distrib]

private lemma total_antitone (w : Finset (V n)) : Antitone (total w) := by
  intro s t hst
  rw [← sub_nonneg, ← total_diff w hst]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma raw_variance (w : Finset (V n)) (j : ℕ) :
    avg ((1/2)^(j+1)) univ
        (fun s ↦ ∑ x ∈ w, ∑ i, (bias w s x i - bar w (j+1) x i)^2) ≤
      2 * (avg ((1/2)^(j+1)) univ (total w) - avg ((1/2)^j) univ (total w)) := by
  let h := (1/2 : ℝ)^(j+1)
  calc
    _ ≤ 2 * avg h univ (fun s ↦ avg h univ (fun t ↦
          ∑ x ∈ w, ∑ i, (bias w s x i - bias w (s ∪ t) x i)^2)) := by
      simp_rw [avg_sum, mul_sum, bar_eq]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun i _ ↦ ?_
      exact variance_union (by positivity) (half_le (j+1)) univ (fun s ↦ bias w s x i)
    _ = 2 * (avg h univ (total w) -
        avg h univ (fun s ↦ avg h univ (fun t ↦ total w (s ∪ t)))) := by
      have he (s t : Finset (Fin n)) := total_diff w (show s ⊆ s ∪ t from subset_union_left)
      simp_rw [he, avg_sub, avg_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (union_step j (total_antitone w)) _) (by norm_num)

/-- A second mask on the same ballot bounds the mean prediction error by the
energy jump from the preceding scale. -/
theorem sq_bias_le (w : Finset (V n)) (j : ℕ) :
    ∑ z, joint w (j+1) z * ∑ i, (bias w z.1 z.2 i - bar w (j+1) z.2 i)^2 ≤
      2 * (energy w (j+1) - energy w j) := by
  rw [joint_eq, energy, energy, joint_eq, joint_eq, ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (raw_variance w j) (by positivity)

/-- Each error is independent of whether its own vote is hidden. -/
theorem hidden_sq_bias_le (w : Finset (V n)) (j : ℕ) :
    ∑ z, joint w (j+1) z * ∑ i ∈ z.1, (bias w z.1 z.2 i - bar w (j+1) z.2 i)^2 ≤
      2 * (1/2)^(j+1) * (energy w (j+1) - energy w j) := by
  rw [hidden_joint _ _ (fun s x i ↦ (bias w s x i - bar w (j+1) x i)^2) (by
    intro s x i
    simp only [bias, insert_idem]), mul_comm (2:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (sq_bias_le w j) (by positivity)

end P358.SparseDyadic
end
