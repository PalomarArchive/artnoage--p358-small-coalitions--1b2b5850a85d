module

public import P358Proof.Influence

@[expose] public section


/-!
# Uniform parameter bounds for dyadic scales

Write `N = log n`. The bound on j ensures that `h² N` dominates every fixed
multiple of `log N`, uniformly over the scales. We take a list length
`⌈N^6⌉`, threshold `exp(-N/4)`, and `⌈16(D+N)/(N h)⌉` anchors.
-/

noncomputable section
namespace P358.Wide
open Real Filter

/-- A fixed linear function is eventually below the exponential at rate one fourth. -/
private lemma linear_exp {A x : ℝ} (hx : 0 ≤ x) (hb : 32 * A ≤ x) :
    A * x ≤ exp (x / 4) := by
  have he := quadratic_le_exp_of_nonneg (show 0 ≤ x / 4 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hb hx, he, hx]

/-- At every retained scale, the square of the mask probability times N
is at least the fourth root of N. -/
private lemma scale_square {N : ℝ} {j : ℕ} (hN : 0 < N)
    (hj : (j : ℝ) + 1 ≤ log N / 2) :
    exp (log N / 4) ≤ ((1 / 2 : ℝ)^(j+1))^2 * N := by
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
    log_mul (by positivity) hN.ne', log_pow, log_pow, one_div, log_inv]
  push_cast
  have hL : log 2 ≤ 3 / 4 := by linarith only [Real.log_two_lt_d9]
  linarith only [hj, mul_le_mul_of_nonneg_right hL (show 0 ≤ (j : ℝ) + 1 by positivity)]

/-- The mask bound supplies both the room for the list and the minimum log rarity
after multiplying by the mask probability. -/
private lemma scale_room {N c h : ℝ} (hc : 0 < c) (hN : 0 < N) (hL : 1 ≤ log N)
    (hh : 0 < h) (hh' : h ≤ 1)
    (hs : 200000 * (1 + 1 / c) * log N ≤ h ^ 2 * N) :
    28 * log N ≤ N ∧ 30000 ≤ h * N * c := by
  have hhN : h ^ 2 * N ≤ h * N :=
    mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right hh.le hh') hN.le
  have hpos : 0 < 1 / c := by positivity
  constructor
  · have hc' : 28 ≤ 200000 * (1 + 1 / c) := by linarith only [hpos]
    exact (mul_le_mul_of_nonneg_right hc' (by linarith only [hL])).trans
      (hs.trans (hhN.trans (mul_le_of_le_one_left hN.le hh')))
  · apply (div_le_iff₀ hc).mp
    have hc' : 30000 / c ≤ 200000 * (1 + 1 / c) := by
      rw [show (30000 : ℝ) / c = 30000 * (1 / c) by ring]
      linarith only [hpos]
    exact hc'.trans ((le_mul_of_one_le_right (by positivity) hL).trans (hs.trans hhN))

/-- The list length is a fixed power of N. -/
private lemma list_length {N : ℝ} (hN : 200 ≤ N) (hL : 28 * log N ≤ N) :
    let K := ⌈N ^ 6⌉₊
    (K : ℝ) ≤ exp (N / 4) ∧ log ((K : ℝ) + 1) ≤ 7 * log N := by
  intro K
  have hn : 1 ≤ N := by linarith only [hN]
  have hn' : 0 < N := by linarith only [hN]
  have h₆ : 1 ≤ N ^ 6 := one_le_pow₀ hn
  have h₇ : (K : ℝ) + 1 ≤ N ^ 7 := by
    have hu : (K : ℝ) < N ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (show 3 ≤ N by linarith only [hN])
      (show 0 ≤ N ^ 6 by positivity)
    linarith only [hu, h₆, hmul]
  have hc := log_le_log (by positivity) h₇
  rw [log_pow] at hc
  norm_num at hc
  refine ⟨le_trans (le_add_of_nonneg_right zero_le_one) ?_, hc⟩
  apply (log_le_iff_le_exp (by positivity)).mp
  linarith only [hL, hc]

/-- The number of anchors grows with D and with the reciprocal mask probability.
Its product with the log list length is still small compared with h D. -/
private lemma label_cost {N c h D : ℝ} {K k : ℕ}
    (hc : 0 < c) (hN : 0 < N) (hL : 0 ≤ log N) (hh : 0 < h)
    (hlo : c * N ≤ D) (hs : 200000 * (1 + 1 / c) * log N ≤ h ^ 2 * N)
    (hK : log ((K : ℝ) + 1) ≤ 7 * log N)
    (hk : (k : ℝ) * (N * h) ≤ 17 * (D + N)) :
    log (((K : ℝ) + 1)^k) ≤ h * D / 1000 := by
  have hD := (mul_pos hc hN).trans_le hlo
  have hx : D + N ≤ (1 + 1 / c) * D := by
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact add_le_add_right ((le_div_iff₀ hc).mpr (by linarith only [hlo])) _
  have ht : 119000 * (D + N) * log N ≤ h ^ 2 * N * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hD.le)
    have hhx := mul_le_mul_of_nonneg_right hx hL
    linarith only [hhx, mul_nonneg (add_pos hD hN).le hL]
  rw [log_pow]
  refine (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg k)).trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos hN hh)
  linarith only [ht, mul_le_mul_of_nonneg_right hk hL]

/-- The erasure term decreases exponentially even after paying for all the labels. -/
private lemma small_tail {N D h m : ℝ} {k : ℕ}
    (hN : 200 ≤ N) (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 16 * (D + N) ≤ (k : ℝ) * (N * h)) (hm₀ : 0 < m) (hm : log m ≤ D / 2) :
    m * √((exp (-N / 4) ^ k) ^ (h / (2 - h)) * exp D) ≤ 1 / 100 := by
  have hn : 0 < N := by linarith only [hN]
  have hr : h / 2 ≤ h / (2 - h) :=
    div_le_div_of_nonneg_left hh.le (by linarith only [hh']) (by linarith only [hh])
  have hs : √((exp (-N / 4) ^ k) ^ (h / (2 - h)) * exp D) ≤ exp (-(N + D / 2)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(exp_pos _).le, ?_⟩
    rw [← exp_nat_mul, ← exp_mul, ← exp_add, sq, ← exp_add, exp_le_exp]
    linarith only [hk, mul_le_mul_of_nonneg_left hr
      (show 0 ≤ (k : ℝ) * N by positivity)]
  have he := (log_le_iff_le_exp hm₀).mp hm
  refine (mul_le_mul he hs (sqrt_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, show D / 2 + -(N + D / 2) = -N by ring, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hN, add_one_le_exp N])

/-- The degree cutoff and the list length control the first two losses. -/
private lemma list_errors {N c D B : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hcN : 30000 ≤ c * N) (hlo : c * N ≤ D) (hB : B ≤ N ^ 3) :
    let η := c / (100 * N ^ 2)
    let K := ⌈N ^ 6⌉₊
    η * B ≤ D / 100 ∧ 3 * B / (η * K) ≤ 1 / 100 := by
  intro η K
  have heta : 0 < η := by unfold η; positivity
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  constructor
  · have he : η * N ^ 3 = c * N / 100 := by unfold η; field_simp
    linarith only [mul_le_mul_of_nonneg_left hB heta.le, he, hlo]
  · have he : η * N ^ 6 = c * N * N ^ 3 / 100 := by unfold η; field_simp
    have hu : N ^ 6 ≤ (K : ℝ) := Nat.le_ceil _
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hB, he, mul_le_mul_of_nonneg_left hu heta.le,
      mul_le_mul_of_nonneg_right hcN (show 0 ≤ N ^ 3 by positivity)]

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

/-- Uniform error estimates through half the natural logarithm of log n.
The dimension threshold depends only on the lower rarity constant c. -/
theorem params (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j : ℝ) + 1 ≤ log (log n) / 2 →
      ∀ D B : ℝ, c * log n ≤ D → D ≤ (log n)^2 → 0 ≤ B → B ≤ (log n)^3 →
      let h := (1 / 2 : ℝ)^(j+1)
      ∃ (η τ : ℝ) (K k : ℕ),
        0 < η ∧ 0 < τ ∧ τ < 1 ∧ 0 < K ∧ (K : ℝ) ≤ τ * √(n : ℝ) ∧ 1 ≤ D ∧
        (let m := ((K : ℝ) + 1)^k
         let a := h / (2 - h) * (D - 1)
         3 * log (m + 1) + h * η * B +
           a * (3 * B / (η * K) + m * √((τ^k)^(h / (2 - h) : ℝ) * exp D)) ≤
           h * (D / 8)) := by
  have hll : Tendsto (fun n : ℕ ↦ log (log n)) atTop atTop :=
    tendsto_log_atTop.comp eventually_log
  filter_upwards [eventually_gt_atTop 0, eventually_log.eventually (eventually_ge_atTop 200),
    hll.eventually (eventually_ge_atTop 1),
    hll.eventually (eventually_ge_atTop (32 * (200000 * (1 + 1 / c))))]
    with n hn hN hL hlim j hj D B hlo _hhi _hB₀ hB h
  let N := log n
  have hn' : 0 < (n : ℝ) := by positivity
  have hN' : 0 < N := by unfold N; linarith only [hN]
  have hL' : 0 ≤ log N := le_trans zero_le_one hL
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hs : 200000 * (1 + 1 / c) * log N ≤ h ^ 2 * N :=
    (linear_exp hL' hlim).trans (scale_square hN' hj)
  obtain ⟨hl, hlarge⟩ := scale_room hc hN' hL hh hh' hs
  have hcN : 30000 ≤ c * N := by
    have ht := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hN'.le hh') hc.le
    linarith only [hlarge, ht]
  have hD : 1 ≤ D := by linarith only [hcN, hlo]
  have hbig : 1000 ≤ h * D := by
    linarith only [hlarge, mul_le_mul_of_nonneg_left hlo hh.le]
  let η := c / (100 * N ^ 2)
  let K := ⌈N ^ 6⌉₊
  let k := ⌈16 * (D + N) / (N * h)⌉₊
  have hD' : 0 < D := by linarith only [hD]
  have hk : 16 * (D + N) ≤ (k : ℝ) * (N * h) :=
    (div_le_iff₀ (mul_pos hN' hh)).mp (Nat.le_ceil _)
  have hk' : (k : ℝ) * (N * h) ≤ 17 * (D + N) := by
    have hu : (k : ℝ) < 16 * (D + N) / (N * h) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have ht := mul_lt_mul_of_pos_right hu (mul_pos hN' hh)
    rw [add_mul, div_mul_cancel₀ _ (mul_pos hN' hh).ne', one_mul] at ht
    linarith only [ht, hD', mul_le_of_le_one_right hN'.le hh']
  obtain ⟨hsize, hK⟩ := list_length hN hl
  obtain ⟨he, hsmall⟩ := list_errors hc hN' hcN hlo hB
  let m := ((K : ℝ) + 1)^k
  have hm : log m ≤ h * D / 1000 := label_cost hc hN' hL' hh hlo hs hK hk'
  have hm₁ : 1 ≤ m := one_le_pow₀ (by simp)
  have hm₀ : 0 < m := lt_of_lt_of_le zero_lt_one hm₁
  have hlog : log (m + 1) ≤ 1 + h * D / 1000 := by
    have hu : log (m + 1) ≤ log (2 * m) := log_le_log (by positivity)
      (by linarith only [hm₁])
    rw [log_mul (by norm_num) hm₀.ne'] at hu
    linarith only [hu, hm, Real.log_two_lt_d9]
  refine ⟨η, exp (-N / 4), K, k, by unfold η; positivity, exp_pos _,
    exp_lt_one_iff.mpr (by linarith only [hN']), Nat.ceil_pos.mpr (by positivity),
    ?_, hD, ?_⟩
  · rw [sqrt_eq_rpow, rpow_def_of_pos hn', ← exp_add]
    exact hsize.trans_eq (by unfold N; congr 1; ring)
  · apply combine hh hh' hD hbig hlog he hsmall
    exact small_tail hN hh hh' hk hm₀
      (by linarith only [hm, mul_le_of_le_one_left hD'.le hh', hD'])

end P358.Wide
end
