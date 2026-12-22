module

public import P358Proof.Influence

@[expose] public section


/-!
# Parameters for one fixed scale

All constants, including the number of anchors, are independent of dimension.
Take a list of length proportional to `log n` and a threshold `n^(-1/4)`.
The small power used to bound the number of labels may depend on the scale.
-/

noncomputable section
namespace P358.SparseLimit
open Real Filter

/-- An elementary threshold for comparing a linear cost with an exponential. -/
private lemma linear_exp {A ρ N : ℝ} (hρ : 0 < ρ) (hN : 1 ≤ N)
    (h : 2 * (A + 2) / ρ ^ 2 ≤ N) : A * N + 2 ≤ exp (ρ * N) := by
  have hn : 0 ≤ N := by linarith only [hN]
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp h) hn
  have hx := mul_nonneg hρ.le hn
  linarith only [hm, hN, hx, quadratic_le_exp_of_nonneg hx]

/-- At fixed anchor count the number of labels and its logarithm satisfy
both requested bounds once the list length is bounded by a small power of n. -/
private lemma list_bounds {ρ N c D h : ℝ} {K k : ℕ}
    (hρ : 0 < ρ) (hN : 0 ≤ N) (hh : 0 < h) (hlo : c * N ≤ D)
    (hr : ((k : ℝ) + 1) * ρ ≤ min (1 / 4) (h * c / 1000))
    (hK : (K : ℝ) + 1 ≤ exp (ρ * N)) :
    (K : ℝ) ≤ exp (N / 4) ∧ ((K : ℝ) + 1)^k ≤ exp (N / 4) ∧
      log (((K : ℝ) + 1)^k + 1) ≤ 1 + h * D / 1000 := by
  have hr₁ := mul_le_mul_of_nonneg_right (hr.trans (min_le_left _ _)) hN
  have hr₂ := mul_le_mul_of_nonneg_right (hr.trans (min_le_right _ _)) hN
  have hρN := mul_nonneg hρ.le hN
  have hkρN := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hρN
  have hm : ((K : ℝ) + 1)^k ≤ exp (k * (ρ * N)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hK k
  refine ⟨le_trans (le_trans (le_add_of_nonneg_right zero_le_one) hK)
    (exp_le_exp.mpr (by linarith only [hr₁, hkρN])),
    hm.trans (exp_le_exp.mpr (by linarith only [hr₁, hρN])), ?_⟩
  have hm₁ : 1 ≤ ((K : ℝ) + 1)^k := one_le_pow₀ (by simp)
  have ht : log (((K : ℝ) + 1)^k + 1) ≤ log (2 * exp (k * (ρ * N))) :=
    log_le_log (by positivity) (by linarith only [hm, hm₁])
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at ht
  linarith only [ht, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), hr₂, hρN,
    mul_le_mul_of_nonneg_left hlo hh.le]

/-- The factor from erasure dominates even after summing over the list of labels. -/
private lemma small_tail {N D r β m : ℝ} {k : ℕ}
    (hN : 200 ≤ N) (hD : D ≤ β * N) (hk : 4 * (β + 2) ≤ k * r)
    (hm : m ≤ exp (N / 4)) :
    m * √((exp (-N / 4) ^ k) ^ r * exp D) ≤ 1 / 100 := by
  have hn : 0 ≤ N := by linarith only [hN]
  have hs : √((exp (-N / 4) ^ k) ^ r * exp D) ≤ exp (-N) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(exp_pos _).le, ?_⟩
    rw [← exp_nat_mul, ← exp_mul, ← exp_add, sq, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hk hn, hD]
  refine (mul_le_mul hm hs (sqrt_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, show N / 4 + -N = -(3 * N / 4) by ring, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hN, add_one_le_exp (3 * N / 4)])

/-- Assemble the three losses after normalizing by the mask probability. -/
private lemma combine {h η D B x y m : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hD : 1 ≤ D)
    (hlarge : 1000 ≤ h * D) (hm : log (m + 1) ≤ 1 + h * D / 1000)
    (hη : η * B ≤ D / 100) (hx : x ≤ 1 / 100) (hy : y ≤ 1 / 100) :
    3 * log (m + 1) + h * η * B + h / (2 - h) * (D - 1) * (x + y) ≤ h * (D / 8) := by
  have hr : h / (2 - h) ≤ h := div_le_self hh.le (by linarith only [hh'])
  have ha : 0 ≤ h / (2 - h) * (D - 1) :=
    mul_nonneg (div_nonneg hh.le (by linarith only [hh'])) (sub_nonneg.mpr hD)
  have hb : h / (2 - h) * (D - 1) ≤ h * D :=
    mul_le_mul hr (by linarith) (sub_nonneg.mpr hD) hh.le
  linarith only [hlarge, hm, mul_le_mul_of_nonneg_left hη hh.le,
    mul_le_mul_of_nonneg_left (add_le_add hx hy) ha, hb]

/-- For each fixed scale and fixed polynomial density and gain bounds, all
three errors fit in one eighth of the log rarity times the mask probability. -/
theorem params (c β b h : ℝ) (hc : 0 < c) (hβ : 0 < β) (hb : 0 < b)
    (hh : 0 < h) (hh' : h ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ D B : ℝ,
      c * log n ≤ D → D ≤ β * log n → 0 ≤ B → B ≤ b * log n →
      ∃ (η τ : ℝ) (K k : ℕ),
        0 < η ∧ 0 < τ ∧ τ < 1 ∧ 0 < K ∧ (K : ℝ) ≤ τ * √(n : ℝ) ∧ 1 ≤ D ∧
        (let m := ((K : ℝ) + 1)^k
         let a := h / (2 - h) * (D - 1)
         3 * log (m + 1) + h * η * B +
           a * (3 * B / (η * K) + m * √((τ^k)^(h / (2 - h) : ℝ) * exp D)) ≤
           h * (D / 8)) := by
  let η := c / (100 * b)
  have heta : 0 < η := by unfold η; positivity
  let A := 300 * b / η
  have hA : 0 < A := by unfold A; positivity
  have hr : 0 < h / (2 - h) := div_pos hh (by linarith only [hh'])
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * (β + 1) / (h / (2 - h)))
  have hk' : 4 * (β + 2) ≤ k * (h / (2 - h)) := by
    linarith only [hβ, (div_lt_iff₀ hr).mp hk]
  let ρ := min (1 / 4) (h * c / 1000) / ((k : ℝ) + 1)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hrho : ((k : ℝ) + 1) * ρ ≤ min (1 / 4) (h * c / 1000) := by
    exact le_of_eq (by unfold ρ; field_simp)
  filter_upwards [eventually_gt_atTop 0, eventually_log.eventually (eventually_ge_atTop 200),
    eventually_log.eventually (eventually_ge_atTop (1000 / (h * c))),
    eventually_log.eventually (eventually_ge_atTop (2 * (A + 2) / ρ ^ 2))]
    with n hn hN hin hlim D B hlo hhi _hB hB
  have hn' : 0 < (n : ℝ) := by positivity
  have hlog : 0 < log n := by linarith only [hN]
  have hbig := (div_le_iff₀ (mul_pos hh hc)).mp hin
  have hlarge : 1000 ≤ h * D := by
    linarith only [hbig, mul_le_mul_of_nonneg_left hlo hh.le]
  have hD : 1 ≤ D := by
    linarith only [hlarge, mul_le_of_le_one_left ((mul_pos hc hlog).le.trans hlo) hh']
  let K := ⌈A * log n⌉₊
  have hK : 0 < K := Nat.ceil_pos.mpr (mul_pos hA hlog)
  have hKu : (K : ℝ) + 1 ≤ exp (ρ * log n) := by
    refine le_trans ?_ (linear_exp hρ (by linarith only [hN]) hlim)
    unfold K
    linarith only [Nat.ceil_lt_add_one (mul_pos hA hlog).le]
  obtain ⟨hsize, hm, hcost⟩ := list_bounds hρ hlog.le hh hlo hrho hKu
  refine ⟨η, exp (-log n / 4), K, k, heta, exp_pos _, exp_lt_one_iff.mpr
    (by linarith only [hlog]), hK, ?_, hD, ?_⟩
  · rw [sqrt_eq_rpow, rpow_def_of_pos hn', ← exp_add]
    exact hsize.trans_eq (by congr 1; ring)
  · apply combine hh hh' hD hlarge hcost
    · have he : η * b = c / 100 := by unfold η; field_simp
      have he' := mul_le_mul_of_nonneg_left hB heta.le
      rw [← mul_assoc, he] at he'
      linarith only [he', hlo]
    · have hl : 300 * b / η * log n ≤ (K : ℝ) := Nat.le_ceil _
      rw [div_mul_eq_mul_div, div_le_iff₀ heta] at hl
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hB, hl]
    · exact small_tail hN hhi hk' hm

end P358.SparseLimit
end
