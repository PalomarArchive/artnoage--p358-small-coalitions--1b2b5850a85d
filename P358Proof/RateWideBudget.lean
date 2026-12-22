module

public import P358Proof.RateSparseLimit

@[expose] public section


/-!
# Projection budget for the stronger density range

Write N for log n and d for log N / 100. If l < exp (-100 δ), the factor l ^ d
beats the growth N ^ δ by a fixed power of N. The slope bound only needs that
a fixed power of log n grows more slowly than the square root of n.
-/

noncomputable section
namespace P358.Wide
open Real Filter

variable {c δ l N D₀ : ℝ}

/-- The extra power saved by the choice of l is positive. -/
private lemma margin_pos (hl : 0 < l) (hlim : l < exp (-100 * δ)) :
    0 < -log l / 100 - δ := by
  linarith only [(log_lt_iff_lt_exp hl).mpr hlim]

private lemma shrink (hc : 0 < c) (hl : 0 < l) (hlim : l < exp (-100 * δ)) (hN : 0 < N)
    (hlarge : log ((c / 100 + 1) / (c / 100)) / (-log l / 100 - δ) ≤ log N)
    (hD : c * N / 100 + D₀ ≤ (c / 100 + 1) * N ^ (1 + δ)) :
    (c * N / 100 + D₀) * l ^ (log N / 100) ≤ c * N / 100 := by
  let ρ := -log l / 100 - δ
  have hρ : 0 < ρ := margin_pos hl hlim
  have hconst : c / 100 + 1 ≤ c / 100 * exp (ρ * log N) := by
    rw [mul_comm, ← div_le_iff₀ (by positivity), ← log_le_iff_le_exp (by positivity)]
    rw [mul_comm]
    exact (div_le_iff₀ hρ).mp hlarge
  have hid : N ^ (1 + δ) * l ^ (log N / 100) = N / exp (ρ * log N) := by
    rw [rpow_add hN, rpow_one, mul_assoc, rpow_def_of_pos hN, rpow_def_of_pos hl,
      ← exp_add, div_eq_mul_inv N (exp _), ← exp_neg]
    unfold ρ
    congr 2
    ring
  refine (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ l ^ (log N / 100))).trans ?_
  rw [mul_assoc, hid, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right hconst hN.le]

private lemma slope_small {n : ℕ} (hc : 0 < c) (hl : 0 < l) (hn : 0 < n)
    (hN : 1 ≤ N) (hD₀ : 0 ≤ D₀) (hD : c * N / 100 + D₀ ≤ (c / 100 + 1) * N ^ 2)
    (hsmall : N ^ 3 / √(n : ℝ) < l / (5 * (c / 100 + 1))) :
    log N / 100 * (c * N / 100 + D₀) / (l * n) * √(n : ℝ) ≤ 1 / 5 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hd : log N / 100 ≤ N := by linarith only [hN, log_le_sub_one_of_pos hN']
  have hb : log N / 100 * (c * N / 100 + D₀) ≤ l / 5 * √(n : ℝ) := by
    refine (mul_le_mul hd hD (by positivity) hN'.le).trans ?_
    have h := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hsmall
    linarith only [h]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)).trans_eq ?_
  rw [mul_assoc, mul_self_sqrt hn'.le]
  ring

/-- Uniform budget estimates for all allowed starting log rarities. -/
theorem eventually_budget (hc : 0 < c) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hl : 0 < l) (hlim : l < exp (-100 * δ)) :
    ∀ᶠ n : ℕ in atTop,
      let N := log n
      let A := c * N / 100
      let d := log N / 100
      0 < n ∧ 1 ≤ d ∧ N ^ (1 + δ) ≤ N ^ 2 ∧
        ∀ D₀ : ℝ, 0 ≤ D₀ → D₀ ≤ N ^ (1 + δ) →
          (A + D₀) * l ^ d ≤ A ∧ d * (A + D₀) / (l * n) * √(n : ℝ) ≤ 1 / 5 := by
  have hlog : Tendsto (fun n : ℕ ↦ log (log n)) atTop atTop :=
    tendsto_log_atTop.comp eventually_log
  have ht := (log_power_small (↑(3 : ℕ)) (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < l / (5 * (c / 100 + 1)) by positivity))
  filter_upwards [eventually_gt_atTop 0, eventually_log.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop 100), hlog.eventually (eventually_ge_atTop
      (log ((c / 100 + 1) / (c / 100)) / (-log l / 100 - δ))), ht] with n hn hN hd hlarge ht'
  have hu : log n ^ (1 + δ) ≤ log n ^ 2 := by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_le hN (by linarith only [hδ₁])
  have hv : log n ≤ log n ^ (1 + δ) := by
    exact (rpow_one (log n)).symm.le.trans
      (rpow_le_rpow_of_exponent_le hN (by linarith only [hδ]))
  refine ⟨hn, by linarith only [hd], hu, ?_⟩
  intro D hD₀ hD
  have hm : c * log n / 100 + D ≤ (c / 100 + 1) * log n ^ (1 + δ) := by
    linarith only [hD, mul_le_mul_of_nonneg_left hv hc.le]
  rw [rpow_natCast, ← sqrt_eq_rpow] at ht'
  exact ⟨shrink hc hl hlim (zero_lt_one.trans_le hN) hlarge hm,
    slope_small hc hl hn hN hD₀ (hm.trans (mul_le_mul_of_nonneg_left hu (by positivity))) ht'⟩

end P358.Wide
end
