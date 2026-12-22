module

public import P358Proof.RateAnalyticLogSobolev
public import P358Proof.RateBoost

@[expose] public section


/-!
# Unconditional analytical rate bounds and greedy coalition boost (`RateAnalyticBounds.lean`)

Derives unconditional consequences of the sharp Falik–Samorodnitsky inequality
(`RateAnalyticLogSobolev.lean`) with zero cover, panel, or overlap hypotheses:

1. `falik_samorodnitsky_singleton_bound` and `dimension_free_singleton_bound`:
   under singleton control `J_{i} ≤ μ * exp s`,
   `(1 - μ) * (3 + D + log (1 / (exp s - 1))) ≤ 2 * gainSum P`.
2. `analytic_width_gainSum_bound`, `analytic_rate_bound_general`, and
   `analytic_rate_bound_half`:
   for every monotone rule with `μ ≥ 1/2` and `0 < s ≤ log 2`,
   `D * width s ≤ 4 * gainSum P ≤ (4 / log 2) * (n * s)`,
   eliminating the logarithmic loss of `RateSharp` for all bounded `D`, and
   combining with Harper to yield the sharp `min(D, width s)` envelope.
3. `greedy_coalition_boost`, `greedy_reaches_one_minus_eps`, and
   `no_p358_beta_lt_one_ninth`:
   active-coordinate Falik–Samorodnitsky under greedy max-influence selection
   raises the acceptance probability to `1 - ε` using `⌊a * n⌋` voters whenever
   `β < a / (1 - a)`. At `a = 1/10`, this unconditionally rules out any Bourgain
   P358 family (even non-monotone, via `compression`) with exponent `β < 1/9`.
-/

noncomputable section
namespace P358.Rate
open Real Finset Filter
open P358.Reduction OMA.S_bourgain_p358

/-! ## Unconditional singleton-control rate bounds -/

lemma singleton_prob_ge {n : ℕ} (P : V n → Prop) (i : Fin n) :
    prob P ≤ prob (Winner P {i}) := by
  simpa [winner_empty] using pad (empty_subset ({i} : Finset (Fin n))) P

lemma gainSum_pos {n : ℕ} {P : V n → Prop}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1) :
    0 < gainSum P := by
  have hD : 0 < log (1 / prob P) := log_pos ((one_lt_div hp0).mpr hp1)
  have hh := (harper_pair hm hp0).1
  have hL : 0 < log 2 := log_pos (by norm_num)
  nlinarith

lemma sum_sq_singleton_gain_pos {n : ℕ} {P : V n → Prop}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1) :
    0 < ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 := by
  have hB := gainSum_pos hm hp0 hp1
  obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ (univ : Finset (Fin n)),
      0 < (prob (Winner P {i}) - prob P) / prob P := by
    by_contra hall
    push Not at hall
    have hle : gainSum P ≤ 0 := sum_nonpos hall
    linarith
  have hd : 0 < prob (Winner P {i₀}) - prob P := by
    have h := mul_pos hi₀ hp0
    rwa [div_mul_cancel₀ _ hp0.ne'] at h
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, mem_univ i₀, sq_pos_of_pos hd⟩

lemma sum_sq_singleton_gain_le {n : ℕ} {P : V n → Prop} {s : ℝ}
    (hp0 : 0 < prob P) (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 ≤
      prob P ^ 2 * (exp s - 1) * gainSum P := by
  have hterm : ∀ i ∈ (univ : Finset (Fin n)),
      (prob (Winner P {i}) - prob P) ^ 2 ≤
        prob P * (exp s - 1) * (prob (Winner P {i}) - prob P) := by
    intro i _
    have hnn : 0 ≤ prob (Winner P {i}) - prob P := sub_nonneg.mpr (singleton_prob_ge P i)
    have hle : prob (Winner P {i}) - prob P ≤ prob P * (exp s - 1) := by
      linarith [h i]
    nlinarith
  calc ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2
      ≤ ∑ i : Fin n, prob P * (exp s - 1) * (prob (Winner P {i}) - prob P) :=
        sum_le_sum hterm
    _ = prob P * (exp s - 1) * ∑ i : Fin n, (prob (Winner P {i}) - prob P) := by
        rw [← mul_sum]
    _ = prob P ^ 2 * (exp s - 1) * gainSum P := by
        unfold gainSum
        rw [← sum_div]
        field_simp [hp0.ne']

/-- Singleton-control form of Falik–Samorodnitsky in terms of `D = log (1 / prob P)`
and `B = gainSum P`. -/
theorem falik_samorodnitsky_singleton_bound {n : ℕ} {P : V n → Prop} {s : ℝ}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1) (hs : 0 < s)
    (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    (1 - prob P) *
      (2 + log (1 / prob P) + log ((1 - prob P) / ((exp s - 1) * gainSum P))) ≤
      gainSum P := by
  have hB : 0 < gainSum P := gainSum_pos hm hp0 hp1
  have hexp : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have h1mp : 0 < 1 - prob P := sub_pos.mpr hp1
  have hsq_pos := sum_sq_singleton_gain_pos hm hp0 hp1
  have hsq_le := sum_sq_singleton_gain_le hp0 h
  have hfs := falik_samorodnitsky_gainSum hm hp0 hp1
  have hden_pos : 0 < prob P ^ 2 * (exp s - 1) * gainSum P := by positivity
  have hdiv : prob P * (1 - prob P) / (prob P ^ 2 * (exp s - 1) * gainSum P) ≤
      prob P * (1 - prob P) / ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 :=
    div_le_div_of_nonneg_left (mul_pos hp0 h1mp).le hsq_pos hsq_le
  have hlog := log_le_log (div_pos (mul_pos hp0 h1mp) hden_pos) hdiv
  have hsplit : prob P * (1 - prob P) / (prob P ^ 2 * (exp s - 1) * gainSum P) =
      (1 / prob P) * ((1 - prob P) / ((exp s - 1) * gainSum P)) := by
    field_simp [hp0.ne', hexp.ne', hB.ne']
  rw [hsplit, log_mul (one_div_pos.mpr hp0).ne' (div_pos h1mp (mul_pos hexp hB)).ne'] at hlog
  have hstep := mul_le_mul_of_nonneg_left hlog h1mp.le
  linarith

/-- Dimension-free elimination of `log (gainSum P)` from Falik–Samorodnitsky:
`(1 - μ) * (3 + D + log (1 / (exp s - 1))) ≤ 2 * gainSum P`. -/
theorem dimension_free_singleton_bound {n : ℕ} {P : V n → Prop} {s : ℝ}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1) (hs : 0 < s)
    (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    (1 - prob P) * (3 + log (1 / prob P) + log (1 / (exp s - 1))) ≤
      2 * gainSum P := by
  have hB : 0 < gainSum P := gainSum_pos hm hp0 hp1
  have hexp : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have h1mp : 0 < 1 - prob P := sub_pos.mpr hp1
  have hfs := falik_samorodnitsky_singleton_bound hm hp0 hp1 hs h
  have hu : 0 < gainSum P / (1 - prob P) := div_pos hB h1mp
  have hlu := log_le_sub_one_of_pos hu
  have hmul : (1 - prob P) * log (gainSum P / (1 - prob P)) ≤ gainSum P - (1 - prob P) := by
    have hm' := mul_le_mul_of_nonneg_left hlu h1mp.le
    rw [mul_sub, mul_div_cancel₀ _ h1mp.ne', mul_one] at hm'
    exact hm'
  have hlog_eq : log ((1 - prob P) / ((exp s - 1) * gainSum P)) =
      log (1 / (exp s - 1)) - log (gainSum P / (1 - prob P)) := by
    rw [log_div h1mp.ne' (mul_pos hexp hB).ne', log_mul hexp.ne' hB.ne',
      log_div one_ne_zero hexp.ne', log_one, log_div hB.ne' h1mp.ne']
    ring
  rw [hlog_eq] at hfs
  linarith

/-- Direct additive bound linking `D`, `width s`, and `gainSum P` under singleton control. -/
theorem analytic_width_gainSum_bound {n : ℕ} {P : V n → Prop} {s : ℝ}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1)
    (hs : 0 < s) (hsL : s ≤ log 2)
    (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    (1 - prob P) * (log (1 / prob P) + log 2 * width s) ≤ 2 * gainSum P := by
  have h1mp : 0 < 1 - prob P := sub_pos.mpr hp1
  have hexp : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have h1me : 0 < 1 - exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hwidth_eq : log 2 * width s = s + log (1 / (exp s - 1)) := by
    unfold width
    rw [mul_div_cancel₀ _ hlog2.ne']
    have he : 1 - exp (-s) = (exp s - 1) / exp s := by
      rw [exp_neg]; field_simp [(exp_pos s).ne']
    rw [he, log_div hexp.ne' (exp_pos s).ne', log_exp, one_div, log_inv]
    ring
  have hs3 : s ≤ 3 := by
    have hlog2_le : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hbase := dimension_free_singleton_bound hm hp0 hp1 hs h
  rw [hwidth_eq]
  nlinarith

private lemma log2_mul_exp_sub_one_le {s : ℝ} (hs : 0 < s) (hsL : s ≤ log 2) :
    log 2 * (exp s - 1) ≤ s := by
  have hL : 0 < log 2 := hs.trans_le hsL
  have hu : 0 ≤ 1 - s / log 2 := sub_nonneg.mpr ((div_le_one hL).mpr hsL)
  have he := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (log 2)) hu
    (div_pos hs hL).le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hL.ne', exp_zero,
    exp_log (show (0 : ℝ) < 2 by norm_num)] at he
  have h : exp s - 1 ≤ s / log 2 := by linarith only [he]
  rw [mul_comm]
  exact (le_div_iff₀ hL).mp h

/-- General unconditional rate bound from Falik–Samorodnitsky: replaces the
`log (1/s)` factor of `RateSharp` by `O(D / (1 - exp (-D)))`. -/
theorem analytic_rate_bound_general {n : ℕ} {P : V n → Prop} {s : ℝ}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1)
    (hs : 0 < s) (hsL : s ≤ log 2)
    (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    log (1 / prob P) * width s ≤
      (2 / log 2) * (log (1 / prob P) / (1 - prob P)) * gainSum P ∧
    log (1 / prob P) * width s ≤
      (2 / log 2 ^ 2) * (log (1 / prob P) / (1 - prob P)) * (n * s) := by
  have h1mp : 0 < 1 - prob P := sub_pos.mpr hp1
  have hD : 0 < log (1 / prob P) := log_pos ((one_lt_div hp0).mpr hp1)
  have hL : 0 < log 2 := log_pos (by norm_num)
  have hB := analytic_width_gainSum_bound hm hp0 hp1 hs hsL h
  have hw_le : (1 - prob P) * (log 2 * width s) ≤ 2 * gainSum P := by
    nlinarith only [hB, h1mp, hD]
  have h1 : log (1 / prob P) * width s ≤
      (2 / log 2) * (log (1 / prob P) / (1 - prob P)) * gainSum P := by
    have hmul := mul_le_mul_of_nonneg_left hw_le hD.le
    have hpos : 0 < (1 - prob P) * log 2 := mul_pos h1mp hL
    have hrhs : (2 / log 2) * (log (1 / prob P) / (1 - prob P)) * gainSum P =
        (log (1 / prob P) * (2 * gainSum P)) / ((1 - prob P) * log 2) := by
      field_simp [hL.ne', h1mp.ne']
    rw [hrhs, le_div_iff₀ hpos]
    linarith only [hmul]
  refine ⟨h1, ?_⟩
  have hcap := gain_cap hp0 hs h
  have hdisc : log 2 ≤ discount s := by
    unfold discount
    rw [le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hs))]
    exact log2_mul_exp_sub_one_le hs hsL
  have hB_nn : 0 ≤ gainSum P := (gainSum_pos hm hp0 hp1).le
  have hgain_le : log 2 * gainSum P ≤ n * s :=
    (mul_le_mul_of_nonneg_right hdisc hB_nn).trans hcap
  have hcoeff : 0 ≤ (2 / log 2 ^ 2) * (log (1 / prob P) / (1 - prob P)) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hgain_le hcoeff
  have hrew : (2 / log 2 ^ 2) * (log (1 / prob P) / (1 - prob P)) * (log 2 * gainSum P) =
      (2 / log 2) * (log (1 / prob P) / (1 - prob P)) * gainSum P := by
    field_simp [hL.ne', h1mp.ne']
  rw [hrew] at h2
  exact h1.trans h2

private lemma one_sub_exp_neg_ge_half_div_log2 {D : ℝ} (hD0 : 0 ≤ D) (hDL : D ≤ log 2) :
    D / (2 * log 2) ≤ 1 - exp (-D) := by
  have hL : 0 < log 2 := log_pos (by norm_num)
  have ht0 : 0 ≤ D / log 2 := div_nonneg hD0 hL.le
  have ht1 : 0 ≤ 1 - D / log 2 := sub_nonneg.mpr ((div_le_one hL).mpr hDL)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-log 2)) ht1 ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, exp_neg,
    exp_log (show (0 : ℝ) < 2 by norm_num)] at hconv
  have harg : (D / log 2) * -log 2 = -D := by field_simp [hL.ne']
  rw [harg] at hconv
  have hrhs : (1 - D / log 2) * 1 + D / log 2 * 2⁻¹ = 1 - D / (2 * log 2) := by
    field_simp [hL.ne']
    ring
  linarith

/-- For every monotone rule with density `prob P ≥ 1/2` and singleton control at
`0 < s ≤ log 2`, the full rate inequality holds with absolute constant `4` in `gainSum P`
and `4 / log 2` in `n * s`, completely removing the logarithmic loss of `RateSharp`. -/
theorem analytic_rate_bound_half {n : ℕ} {P : V n → Prop} {s : ℝ}
    (hm : Monotone P) (hp_half : 1 / 2 ≤ prob P) (hp1 : prob P < 1)
    (hs : 0 < s) (hsL : s ≤ log 2)
    (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    log (1 / prob P) * width s ≤ 4 * gainSum P ∧
    log (1 / prob P) * width s ≤ (4 / log 2) * (n * s) := by
  have hp0 : 0 < prob P := by linarith
  have h1mp : 0 < 1 - prob P := sub_pos.mpr hp1
  have hD0 : 0 ≤ log (1 / prob P) := (log_pos ((one_lt_div hp0).mpr hp1)).le
  have hDL : log (1 / prob P) ≤ log 2 := by
    have hle : 1 / prob P ≤ 2 := by
      rw [div_le_iff₀ hp0]
      linarith
    exact log_le_log (one_div_pos.mpr hp0) hle
  have hexpD : exp (-log (1 / prob P)) = prob P := by
    rw [one_div, log_inv, neg_neg, exp_log hp0]
  have hsec := one_sub_exp_neg_ge_half_div_log2 hD0 hDL
  rw [hexpD] at hsec
  have hL : 0 < log 2 := log_pos (by norm_num)
  have hratio : log (1 / prob P) / (1 - prob P) ≤ 2 * log 2 := by
    rw [div_le_iff₀ h1mp]
    have hmul := mul_le_mul_of_nonneg_left hsec (show 0 ≤ 2 * log 2 by positivity)
    rw [mul_div_cancel₀ _ (show (2 * log 2) ≠ 0 by positivity)] at hmul
    linarith
  obtain ⟨hgen1, hgen2⟩ := analytic_rate_bound_general hm hp0 hp1 hs hsL h
  have hB_nn : 0 ≤ gainSum P := (gainSum_pos hm hp0 hp1).le
  have hns_nn : 0 ≤ (n : ℝ) * s := by positivity
  constructor
  · calc log (1 / prob P) * width s
        ≤ (2 / log 2) * (log (1 / prob P) / (1 - prob P)) * gainSum P := hgen1
      _ ≤ (2 / log 2) * (2 * log 2) * gainSum P := by
          gcongr
      _ = 4 * gainSum P := by field_simp [hL.ne']; ring
  · calc log (1 / prob P) * width s
        ≤ (2 / log 2 ^ 2) * (log (1 / prob P) / (1 - prob P)) * (n * s) := hgen2
      _ ≤ (2 / log 2 ^ 2) * (2 * log 2) * (n * s) := by
          gcongr
      _ = (4 / log 2) * (n * s) := by field_simp [hL.ne']; ring

/-- Combined Harper + Falik–Samorodnitsky envelope: the singleton loss factor is
at most `min (log 2 * width s, (2 / log 2) * D / (1 - exp (-D)))`. -/
theorem combined_harper_fs_bound {n : ℕ} {P : V n → Prop} {s : ℝ}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1)
    (hs : 0 < s) (hsL : s ≤ log 2)
    (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    log (1 / prob P) * width s ≤
      min (log 2 * width s) ((2 / log 2) * (log (1 / prob P) / (1 - prob P))) * gainSum P := by
  have hw := width_pos hs
  have hharper : log (1 / prob P) * width s ≤ (log 2 * width s) * gainSum P := by
    have hh := (harper_pair hm hp0).1
    have hmul := mul_le_mul_of_nonneg_right hh hw.le
    linarith
  have hfs := (analytic_rate_bound_general hm hp0 hp1 hs hsL h).1
  rw [min_mul_of_nonneg _ _ (gainSum_pos hm hp0 hp1).le]
  exact le_min hharper hfs

/-! ## Active-coordinate Falik–Samorodnitsky and greedy coalition boost -/

/-- Active-coordinate version of Falik–Samorodnitsky: dummy coordinates `i ∈ S`
contribute zero to `gainSum P` and to `∑ (J_{i} - μ)^2`, reducing `n` to `n - |S|`. -/
theorem falik_samorodnitsky_active {n : ℕ} {P : V n → Prop} (hm : Monotone P)
    (hp0 : 0 < prob P) (hp1 : prob P < 1) (S : Finset (Fin n))
    (hdummy : ∀ i ∈ S, prob (Winner P {i}) = prob P)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hcap : ∀ i ∉ S, prob (Winner P {i}) - prob P ≤ prob P * Δ) :
    let m : ℝ := (n - S.card : ℕ)
    0 < m ∧
    (1 - prob P) * (2 + log (1 / prob P) + log ((1 - prob P) / (m * Δ ^ 2))) ≤ m * Δ := by
  intro m
  have hcard : (univ \ S).card = n - S.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  have hm_eq : m = ((univ \ S).card : ℝ) := by dsimp only [m]; rw [hcard]
  have hgain_split : gainSum P = ∑ i ∈ univ \ S, (prob (Winner P {i}) - prob P) / prob P := by
    unfold gainSum
    symm
    refine sum_subset (sdiff_subset) fun i _ hi ↦ ?_
    have hiS : i ∈ S := by
      by_contra hnot
      exact hi (mem_sdiff.mpr ⟨mem_univ i, hnot⟩)
    simp [hdummy i hiS]
  have hB_pos : 0 < gainSum P := gainSum_pos hm hp0 hp1
  have hnonempty : (univ \ S).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hgain_split, hempty, sum_empty] at hB_pos
    linarith
  have hm_pos : 0 < m := by
    rw [hm_eq]
    exact Nat.cast_pos.mpr hnonempty.card_pos
  have hB_le : gainSum P ≤ m * Δ := by
    rw [hgain_split, hm_eq]
    calc ∑ i ∈ univ \ S, (prob (Winner P {i}) - prob P) / prob P
        ≤ ∑ _i ∈ univ \ S, Δ := by
          refine sum_le_sum fun i hi ↦ ?_
          rw [div_le_iff₀ hp0]
          have hiS : i ∉ S := (mem_sdiff.mp hi).2
          linarith [hcap i hiS]
      _ = ((univ \ S).card : ℝ) * Δ := by simp
  have hsq_split : ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 =
      ∑ i ∈ univ \ S, (prob (Winner P {i}) - prob P) ^ 2 := by
    symm
    refine sum_subset sdiff_subset fun i _ hi ↦ ?_
    have hiS : i ∈ S := by
      by_contra hnot
      exact hi (mem_sdiff.mpr ⟨mem_univ i, hnot⟩)
    simp [hdummy i hiS]
  have hsq_le : ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 ≤
      m * (prob P * Δ) ^ 2 := by
    rw [hsq_split, hm_eq]
    calc ∑ i ∈ univ \ S, (prob (Winner P {i}) - prob P) ^ 2
        ≤ ∑ _i ∈ univ \ S, (prob P * Δ) ^ 2 := by
          refine sum_le_sum fun i hi ↦ ?_
          have hiS : i ∉ S := (mem_sdiff.mp hi).2
          exact pow_le_pow_left₀ (sub_nonneg.mpr (singleton_prob_ge P i)) (hcap i hiS) 2
      _ = ((univ \ S).card : ℝ) * (prob P * Δ) ^ 2 := by simp
  have hsq_pos := sum_sq_singleton_gain_pos hm hp0 hp1
  have h1mp : 0 < 1 - prob P := sub_pos.mpr hp1
  have hden_pos : 0 < m * (prob P * Δ) ^ 2 := by positivity
  have hdiv : prob P * (1 - prob P) / (m * (prob P * Δ) ^ 2) ≤
      prob P * (1 - prob P) / ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 :=
    div_le_div_of_nonneg_left (mul_pos hp0 h1mp).le hsq_pos hsq_le
  have hlog := log_le_log (div_pos (mul_pos hp0 h1mp) hden_pos) hdiv
  have hsplit_eq : prob P * (1 - prob P) / (m * (prob P * Δ) ^ 2) =
      (1 / prob P) * ((1 - prob P) / (m * Δ ^ 2)) := by
    field_simp [hp0.ne', hm_pos.ne', hΔ.ne']
  rw [hsplit_eq, log_mul (one_div_pos.mpr hp0).ne' (div_pos h1mp (by positivity)).ne'] at hlog
  have hfs := falik_samorodnitsky_gainSum hm hp0 hp1
  have hmul := mul_le_mul_of_nonneg_left hlog h1mp.le
  exact ⟨hm_pos, by linarith⟩

/-- Greedy chain starting from an arbitrary initial coalition `S₀`. -/
def greedyFrom {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => S₀
  | t + 1 =>
    let S := greedyFrom P S₀ t
    if h : (univ \ S).Nonempty then
      insert (Classical.choose (exists_max_image (univ \ S)
        (fun j ↦ prob (Winner P (insert j S))) h)) S
    else S

lemma greedyFrom_card {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) :
    ∀ t : ℕ, S₀.card + t ≤ n → (greedyFrom P S₀ t).card = S₀.card + t
  | 0, _ => by simp [greedyFrom]
  | t + 1, htn => by
    have ih := greedyFrom_card P S₀ t (by omega)
    have hcard_sdiff : (univ \ greedyFrom P S₀ t).card = n - (S₀.card + t) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ih]
    have hne : (univ \ greedyFrom P S₀ t).Nonempty := by
      rw [← card_pos, hcard_sdiff]
      omega
    have hspec := Classical.choose_spec (exists_max_image (univ \ greedyFrom P S₀ t)
      (fun j ↦ prob (Winner P (insert j (greedyFrom P S₀ t)))) hne)
    have hnotmem : Classical.choose (exists_max_image (univ \ greedyFrom P S₀ t)
        (fun j ↦ prob (Winner P (insert j (greedyFrom P S₀ t)))) hne) ∉ greedyFrom P S₀ t :=
      (mem_sdiff.mp hspec.1).2
    simp only [greedyFrom, hne, ↓reduceDIte, card_insert_of_notMem hnotmem, ih]
    omega

lemma greedyFrom_subset_succ {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) (t : ℕ) :
    greedyFrom P S₀ t ⊆ greedyFrom P S₀ (t + 1) := by
  simp only [greedyFrom]
  split_ifs
  · exact subset_insert _ _
  · exact subset_rfl

lemma greedyFrom_mono_set {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) {s t : ℕ} (h : s ≤ t) :
    greedyFrom P S₀ s ⊆ greedyFrom P S₀ t := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (greedyFrom_subset_succ P S₀ _)

lemma greedyFrom_prob_mono {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) {s t : ℕ} (h : s ≤ t) :
    prob (Winner P (greedyFrom P S₀ s)) ≤ prob (Winner P (greedyFrom P S₀ t)) :=
  pad (greedyFrom_mono_set P S₀ h) P

lemma greedyFrom_step_max {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) {t : ℕ}
    (ht : S₀.card + t < n) {j : Fin n} (hj : j ∉ greedyFrom P S₀ t) :
    prob (Winner (Winner P (greedyFrom P S₀ t)) {j}) ≤
      prob (Winner P (greedyFrom P S₀ (t + 1))) := by
  have ih := greedyFrom_card P S₀ t ht.le
  have hne : (univ \ greedyFrom P S₀ t).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ih]
    omega
  have hspec := Classical.choose_spec (exists_max_image (univ \ greedyFrom P S₀ t)
    (fun r ↦ prob (Winner P (insert r (greedyFrom P S₀ t)))) hne)
  have hjoin : Winner (Winner P (greedyFrom P S₀ t)) {j} =
      Winner P (insert j (greedyFrom P S₀ t)) := by
    rw [winner_join]
    congr 1
    ext x; simp
  rw [hjoin]
  simpa only [greedyFrom, hne, ↓reduceDIte] using hspec.2 j (mem_sdiff.mpr ⟨mem_univ j, hj⟩)

/-- Greedy chain of coalitions starting from `∅`. -/
def greedySet {n : ℕ} (P : V n → Prop) (t : ℕ) : Finset (Fin n) :=
  greedyFrom P ∅ t

lemma greedySet_card {n : ℕ} (P : V n → Prop) (t : ℕ) (htn : t ≤ n) :
    (greedySet P t).card = t := by
  simpa [greedySet] using greedyFrom_card P ∅ t (by simpa using htn)

lemma greedySet_prob_mono {n : ℕ} (P : V n → Prop) {s t : ℕ} (h : s ≤ t) :
    prob (Winner P (greedySet P s)) ≤ prob (Winner P (greedySet P t)) :=
  greedyFrom_prob_mono P ∅ h

lemma greedySet_step_max {n : ℕ} (P : V n → Prop) {t : ℕ} (ht : t < n)
    {j : Fin n} (hj : j ∉ greedySet P t) :
    prob (Winner (Winner P (greedySet P t)) {j}) ≤
      prob (Winner P (greedySet P (t + 1))) :=
  greedyFrom_step_max P ∅ (by simpa using ht) hj

private lemma log_one_add_ge_div {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [log_inv] at h
  have hr : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp [h1x.ne']; ring
  linarith

private lemma harmonic_tail_ge_log {n k : ℕ} (hk : k ≤ n) :
    log (((n : ℝ) + 1) / ((n - k : ℕ) + 1 : ℝ)) ≤
      ∑ t ∈ range k, (1 / ((n - t : ℕ) : ℝ)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have ih' := ih hkn
    rw [sum_range_succ]
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - k by omega)
    have hcast : ((n - k : ℕ) : ℝ) = ((n - (k + 1) : ℕ) : ℝ) + 1 := by
      have : n - k = n - (k + 1) + 1 := by omega
      exact_mod_cast this
    have hstep : log ((((n - k : ℕ) : ℝ) + 1) / ((n - k : ℕ) : ℝ)) ≤
        1 / ((n - k : ℕ) : ℝ) := by
      have h := log_le_sub_one_of_pos (div_pos (by linarith : 0 < ((n - k : ℕ) : ℝ) + 1) hnk_pos)
      have he : (((n - k : ℕ) : ℝ) + 1) / ((n - k : ℕ) : ℝ) - 1 = 1 / ((n - k : ℕ) : ℝ) := by
        field_simp [hnk_pos.ne']
        ring
      linarith
    have htel : log (((n : ℝ) + 1) / ((n - (k + 1) : ℕ) + 1 : ℝ)) =
        log (((n : ℝ) + 1) / ((n - k : ℕ) + 1 : ℝ)) +
        log ((((n - k : ℕ) : ℝ) + 1) / ((n - k : ℕ) : ℝ)) := by
      rw [← hcast]
      have h1 : 0 < (n : ℝ) + 1 := by positivity
      have h2 : 0 < ((n - k : ℕ) : ℝ) + 1 := by positivity
      rw [log_div h1.ne' hnk_pos.ne', log_div h1.ne' h2.ne', log_div h2.ne' hnk_pos.ne']
      ring
    linarith

/-- One step of the finite-`n` greedy Falik–Samorodnitsky recurrence. -/
theorem greedy_step_recurrence {n k t : ℕ} {P : V n → Prop} {δ ε₀ : ℝ}
    (hm : Monotone P) (hp0 : 0 < prob P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε₀)
    (htk : t < k) (hkn : k < n)
    (hsmall : 2 * (log (1 / prob P) + log (n : ℝ)) ≤ ε₀ * ((n - k : ℕ) : ℝ))
    (hD_ge : 1 ≤ log (1 / prob P) + log (n : ℝ))
    (hμ_le : prob (Winner P (greedySet P t)) ≤ δ) :
    let c := (1 - δ) / (1 + ε₀)
    let R := 2 * log (log (1 / prob P) + log (n : ℝ)) + log (4 / (1 - δ))
    let m : ℝ := (n - t : ℕ)
    log (1 / prob (Winner P (greedySet P (t + 1)))) + log ((n - (t + 1) : ℕ) : ℝ) - R ≤
      (1 - c / m) * (log (1 / prob (Winner P (greedySet P t))) + log m - R) := by
  intro c R m
  let S := greedySet P t
  let Q := Winner P S
  let μ := prob Q
  let μ' := prob (Winner P (greedySet P (t + 1)))
  have hQmono : Monotone Q := winner_mono hm S
  have hμ_ge : prob P ≤ μ := by
    simpa [Q, S, μ, greedySet, greedyFrom, winner_empty] using greedySet_prob_mono P (Nat.zero_le t)
  have hμ0 : 0 < μ := hp0.trans_le hμ_ge
  have hμ1 : μ < 1 := hμ_le.trans_lt hδ1
  have hS_card : S.card = t := greedySet_card P t (htk.trans hkn).le
  have hm_ge : ((n - k : ℕ) : ℝ) ≤ m := by
    dsimp only [m]; exact_mod_cast (show n - k ≤ n - t by omega)
  have hm_pos : 0 < m := by
    dsimp only [m]; exact_mod_cast (show 0 < n - t by omega)
  have hm_le_n : m ≤ (n : ℝ) := by
    dsimp only [m]; exact_mod_cast (show n - t ≤ n by omega)
  have hD_le : log (1 / μ) ≤ log (1 / prob P) :=
    log_le_log (one_div_pos.mpr hμ0) (one_div_le_one_div_of_le hp0 hμ_ge)
  have hD_pos : 0 < log (1 / μ) := log_pos ((one_lt_div hμ0).mpr hμ1)
  have hlogm_nn : 0 ≤ log m := log_nonneg (by dsimp only [m]; exact_mod_cast (show 1 ≤ n - t by omega))
  have hlogm_le : log m ≤ log (n : ℝ) := log_le_log hm_pos hm_le_n
  have hdummy : ∀ i ∈ S, prob (Winner Q {i}) = μ := by
    intro i hi
    have hjoin : Winner Q {i} = Q := by
      dsimp only [Q]
      rw [winner_join]
      congr 1
      ext x; simp [hi]
    rw [hjoin]
  let Δ := (μ' - μ) / μ
  have hμ'_gt : μ < μ' := by
    have hB := gainSum_pos hQmono hμ0 hμ1
    obtain ⟨j, _, hj_pos⟩ : ∃ i ∈ (univ : Finset (Fin n)),
        0 < (prob (Winner Q {i}) - μ) / μ := by
      by_contra hall
      push Not at hall
      have hle : gainSum Q ≤ 0 := sum_nonpos hall
      linarith only [hB, hle]
    have hj_notS : j ∉ S := by
      intro hjS
      rw [hdummy j hjS, sub_self, zero_div] at hj_pos
      linarith only [hj_pos]
    have hj_gt : μ < prob (Winner Q {j}) := by
      have h := mul_pos hj_pos hμ0
      rw [div_mul_cancel₀ _ hμ0.ne'] at h
      linarith only [h]
    exact hj_gt.trans_le (greedySet_step_max P (htk.trans hkn) hj_notS)
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hμ'_gt) hμ0
  have hμ'_pos : 0 < μ' := hμ0.trans hμ'_gt
  have h1_add_Δ : 1 + Δ = μ' / μ := by
    dsimp only [Δ]; field_simp [hμ0.ne']; ring
  have hdrop : log (1 / μ) - log (1 / μ') = log (1 + Δ) := by
    rw [h1_add_Δ, one_div, one_div, log_inv, log_inv, log_div hμ'_pos.ne' hμ0.ne']
    ring
  have hcap : ∀ i ∉ S, prob (Winner Q {i}) - μ ≤ μ * Δ := by
    intro i hi
    have hmax := greedySet_step_max P (htk.trans hkn) hi
    have heq : μ * Δ = μ' - μ := by dsimp only [Δ]; field_simp [hμ0.ne']
    linarith only [hmax, heq]
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hR_nn : 0 ≤ R := by
    have h1 : 0 ≤ log (log (1 / prob P) + log (n : ℝ)) := log_nonneg hD_ge
    have h2 : 0 ≤ log (4 / (1 - δ)) := log_nonneg (by
      rw [one_le_div h1mδ]; linarith only [hδ0, hδ1])
    dsimp only [R]; linarith only [h1, h2]
  have hc_pos : 0 < c := div_pos h1mδ (by linarith only [hε0])
  have hstep_drop : (c / m) * (log (1 / μ) + log m - R) ≤ log (1 + Δ) := by
    let u := 2 * (log (1 / μ) + log m) / m
    have hu_le : u ≤ ε₀ := by
      dsimp only [u]
      rw [div_le_iff₀ hm_pos]
      have h1 : 2 * (log (1 / μ) + log m) ≤ 2 * (log (1 / prob P) + log (n : ℝ)) := by
        linarith only [hD_le, hlogm_le]
      have h2 : ε₀ * ((n - k : ℕ) : ℝ) ≤ ε₀ * m := mul_le_mul_of_nonneg_left hm_ge hε0.le
      linarith only [h1, hsmall, h2]
    have hu_nn : 0 ≤ u := div_nonneg (by linarith only [hD_pos, hlogm_nn]) hm_pos.le
    by_cases hcase : u ≤ Δ
    · have hlog1 : log (1 + u) ≤ log (1 + Δ) :=
        log_le_log (by linarith only [hu_nn]) (by linarith only [hcase])
      have hlog2 := log_one_add_ge_div hu_nn
      have hdiv : u / (1 + ε₀) ≤ u / (1 + u) :=
        div_le_div_of_nonneg_left hu_nn (by linarith only [hu_nn]) (by linarith only [hu_le])
      have hbig : (c / m) * (log (1 / μ) + log m - R) ≤ u / (1 + ε₀) := by
        have hrew : u / (1 + ε₀) = ((2 / (1 + ε₀)) / m) * (log (1 / μ) + log m) := by
          dsimp only [u]; ring
        rw [hrew]
        have hc2 : c / m ≤ (2 / (1 + ε₀)) / m := by
          apply div_le_div_of_nonneg_right _ hm_pos.le
          apply div_le_div_of_nonneg_right _ (by linarith only [hε0])
          linarith only [hδ0]
        have h1 : (c / m) * (log (1 / μ) + log m - R) ≤ (c / m) * (log (1 / μ) + log m) :=
          mul_le_mul_of_nonneg_left (by linarith only [hR_nn]) (div_nonneg hc_pos.le hm_pos.le)
        have h2 : (c / m) * (log (1 / μ) + log m) ≤
            ((2 / (1 + ε₀)) / m) * (log (1 / μ) + log m) :=
          mul_le_mul_of_nonneg_right hc2 (by linarith only [hD_pos, hlogm_nn])
        exact h1.trans h2
      linarith only [hlog1, hlog2, hdiv, hbig]
    · push Not at hcase
      by_cases hsign : log (1 / μ) + log m - R ≤ 0
      · have hlhs_np : (c / m) * (log (1 / μ) + log m - R) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc_pos.le hm_pos.le) hsign
        have hrhs_nn : 0 ≤ log (1 + Δ) := log_nonneg (by linarith only [hΔ_pos])
        linarith only [hlhs_np, hrhs_nn]
      · push Not at hsign
        have hfs := (falik_samorodnitsky_active hQmono hμ0 hμ1 S hdummy hΔ_pos hcap).2
        rw [hS_card] at hfs
        have hΔ_le_u : Δ ≤ u := hcase.le
        have hD_pos' : 0 < log (1 / prob P) + log (n : ℝ) := by linarith only [hD_ge]
        have hsq_le : m * Δ ^ 2 ≤ 4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m := by
          have h1 : Δ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hΔ_pos.le hΔ_le_u 2
          have h2 : m * u ^ 2 = 4 * (log (1 / μ) + log m) ^ 2 / m := by
            dsimp only [u]; field_simp [hm_pos.ne']; ring
          have h3 : (log (1 / μ) + log m) ^ 2 ≤ (log (1 / prob P) + log (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hD_pos, hlogm_nn])
              (by linarith only [hD_le, hlogm_le]) 2
          calc m * Δ ^ 2 ≤ m * u ^ 2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
            _ = 4 * (log (1 / μ) + log m) ^ 2 / m := h2
            _ ≤ 4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m := by
                apply div_le_div_of_nonneg_right _ hm_pos.le
                linarith only [h3]
        have h1mμ : 1 - δ ≤ 1 - μ := by linarith only [hμ_le]
        have hden_big_pos : 0 < 4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m :=
          div_pos (mul_pos (by norm_num) (sq_pos_of_pos hD_pos')) hm_pos
        have hnum_pos : 0 < (1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m) :=
          div_pos h1mδ hden_big_pos
        have hmΔ2_pos : 0 < m * Δ ^ 2 := mul_pos hm_pos (sq_pos_of_pos hΔ_pos)
        have hratio_le : (1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m) ≤
            (1 - μ) / (m * Δ ^ 2) := by
          calc (1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m)
              ≤ (1 - μ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m) :=
                div_le_div_of_nonneg_right h1mμ hden_big_pos.le
            _ ≤ (1 - μ) / (m * Δ ^ 2) :=
                div_le_div_of_nonneg_left (sub_pos.mpr hμ1).le hmΔ2_pos hsq_le
        have hlog_ge := log_le_log hnum_pos hratio_le
        have hlog_simp : log ((1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m)) =
            log m - R := by
          dsimp only [R]
          have h4δ_pos : 0 < 4 / (1 - δ) := div_pos (by norm_num) h1mδ
          have hrew : (1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m) =
              m / ((log (1 / prob P) + log (n : ℝ)) ^ 2 * (4 / (1 - δ))) := by
            field_simp [h1mδ.ne', hD_pos'.ne', hm_pos.ne']
          rw [hrew, log_div hm_pos.ne' (mul_pos (sq_pos_of_pos hD_pos') h4δ_pos).ne',
            log_mul (sq_pos_of_pos hD_pos').ne' h4δ_pos.ne', log_pow]
          ring
        rw [hlog_simp] at hlog_ge
        have hmΔ_ge : (1 - δ) * (log (1 / μ) + log m - R) ≤ m * Δ := by
          have h1 : (1 - δ) * (log (1 / μ) + log m - R) ≤
              (1 - μ) * (log (1 / μ) + log m - R) :=
            mul_le_mul_of_nonneg_right h1mμ hsign.le
          have h2 : (1 - μ) * (log (1 / μ) + log m - R) ≤
              (1 - μ) * (2 + log (1 / μ) + log ((1 - μ) / (m * Δ ^ 2))) := by
            apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr hμ1).le
            linarith only [hlog_ge]
          exact (h1.trans h2).trans hfs
        have hlogΔ : Δ / (1 + ε₀) ≤ log (1 + Δ) := by
          have h1 := log_one_add_ge_div hΔ_pos.le
          have h2 : Δ / (1 + ε₀) ≤ Δ / (1 + Δ) :=
            div_le_div_of_nonneg_left hΔ_pos.le (by linarith only [hΔ_pos])
              (by linarith only [hΔ_le_u, hu_le])
          exact h2.trans h1
        have hfinal : (c / m) * (log (1 / μ) + log m - R) ≤ Δ / (1 + ε₀) := by
          have hdiv := div_le_div_of_nonneg_right hmΔ_ge
            (mul_pos (by linarith only [hε0] : 0 < 1 + ε₀) hm_pos).le
          have hl : (1 - δ) * (log (1 / μ) + log m - R) / ((1 + ε₀) * m) =
              (c / m) * (log (1 / μ) + log m - R) := by
            dsimp only [c]; field_simp [hm_pos.ne']
          have hr : m * Δ / ((1 + ε₀) * m) = Δ / (1 + ε₀) := by
            field_simp [hm_pos.ne']
          linarith only [hdiv, hl, hr]
        exact hfinal.trans hlogΔ
  have hlogm_dec : log ((n - (t + 1) : ℕ) : ℝ) ≤ log m := by
    apply log_le_log
    · exact_mod_cast (show 0 < n - (t + 1) by omega)
    · dsimp only [m]; exact_mod_cast (show n - (t + 1) ≤ n - t by omega)
  have hfinal_eq : log (1 / μ') ≤ log (1 / μ) - (c / m) * (log (1 / μ) + log m - R) := by
    linarith only [hdrop, hstep_drop]
  linarith only [hfinal_eq, hlogm_dec]

/-- Finite-`n` greedy coalition boost: either `greedySet P k` already achieves
acceptance probability `> δ`, or its log-reciprocal density contracts by the
explicit factor `((n - k + 1) / (n + 1)) ^ c`. -/
theorem greedy_coalition_boost {n k : ℕ} {P : V n → Prop} {δ ε₀ : ℝ}
    (hm : Monotone P) (hp0 : 0 < prob P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε₀) (hkn : k < n)
    (hsmall : 2 * (log (1 / prob P) + log (n : ℝ)) ≤ ε₀ * ((n - k : ℕ) : ℝ))
    (hD_ge : 1 ≤ log (1 / prob P) + log (n : ℝ))
    (hA0_nn : 0 ≤ log (1 / prob P) + log (n : ℝ) -
      (2 * log (log (1 / prob P) + log (n : ℝ)) + log (4 / (1 - δ)))) :
    let c := (1 - δ) / (1 + ε₀)
    let R := 2 * log (log (1 / prob P) + log (n : ℝ)) + log (4 / (1 - δ))
    δ < prob (Winner P (greedySet P k)) ∨
    log (1 / prob (Winner P (greedySet P k))) + log ((n - k : ℕ) : ℝ) - R ≤
      (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c *
        (log (1 / prob P) + log (n : ℝ) - R) := by
  intro c R
  by_cases hwin : δ < prob (Winner P (greedySet P k))
  · exact Or.inl hwin
  · right
    push Not at hwin
    let A : ℕ → ℝ := fun t ↦
      log (1 / prob (Winner P (greedySet P t))) + log ((n - t : ℕ) : ℝ) - R
    have hc_pos : 0 < c := div_pos (sub_pos.mpr hδ1) (by linarith)
    have hc_lt1 : c < 1 := by
      dsimp only [c]; rw [div_lt_one (by linarith)]; linarith
    have hprod_bound : ∀ t : ℕ, t ≤ k →
        A t ≤ A 0 * ∏ j ∈ range t, (1 - c / ((n - j : ℕ) : ℝ)) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht1
        have htk : t < k := ht1
        have hμ_le : prob (Winner P (greedySet P t)) ≤ δ :=
          (greedySet_prob_mono P htk.le).trans hwin
        have hstep := greedy_step_recurrence hm hp0 hδ0 hδ1 hε0 htk hkn hsmall hD_ge hμ_le
        have hm_ge1 : (1 : ℝ) ≤ ((n - t : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n - t by omega)
        have hfac_nn : 0 ≤ 1 - c / ((n - t : ℕ) : ℝ) := by
          have hcm : c / ((n - t : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          linarith
        rw [prod_range_succ]
        have hih := mul_le_mul_of_nonneg_left (ih htk.le) hfac_nn
        have hstep' : A (t + 1) ≤ (1 - c / ((n - t : ℕ) : ℝ)) * A t := hstep
        linarith [hstep'.trans hih]
    have hAk := hprod_bound k le_rfl
    have hA0_eq : A 0 = log (1 / prob P) + log (n : ℝ) - R := by
      simp [A, greedySet, greedyFrom, winner_empty]
    have hprod_le_exp : ∏ j ∈ range k, (1 - c / ((n - j : ℕ) : ℝ)) ≤
        exp (-c * ∑ j ∈ range k, (1 / ((n - j : ℕ) : ℝ))) := by
      rw [mul_sum, exp_sum]
      refine prod_le_prod₀ ?_ ?_
      · intro j hj
        have hjk : j < k := mem_range.mp hj
        have hm_ge1 : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n - j by omega)
        have hcm : c / ((n - j : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith
      · intro j _
        have he := add_one_le_exp (-(c / ((n - j : ℕ) : ℝ)))
        have hrew : -c * (1 / ((n - j : ℕ) : ℝ)) = -(c / ((n - j : ℕ) : ℝ)) := by ring
        rw [hrew]
        linarith
    have hharm := harmonic_tail_ge_log hkn.le
    have hexp_le : exp (-c * ∑ j ∈ range k, (1 / ((n - j : ℕ) : ℝ))) ≤
        (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c := by
      have hpos1 : 0 < ((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) := by positivity
      rw [rpow_def_of_pos hpos1]
      apply exp_le_exp.mpr
      have hinv : log (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) =
          -log (((n : ℝ) + 1) / ((n - k : ℕ) + 1 : ℝ)) := by
        rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)]
        ring
      rw [hinv]
      have hmul := mul_le_mul_of_nonneg_left hharm hc_pos.le
      linarith
    have hprod_final := hprod_le_exp.trans hexp_le
    rw [hA0_eq] at hAk
    have hmul := mul_le_mul_of_nonneg_left hprod_final hA0_nn
    linarith only [hAk, hmul]

/-! ## Asymptotic 1 - ε amplification for `β < a / (1 - a)` and P358 exclusion for `β < 1 / 9` -/

private lemma eventually_log_le_linear {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, log (n : ℝ) ≤ C * (n : ℝ) := by
  have hh := (log_power_small 1 (show (0 : ℝ) < 1 by norm_num)).eventually (gt_mem_nhds hC)
  filter_upwards [hh, eventually_gt_atTop 0] with n hn hnpos
  rw [rpow_one, rpow_one] at hn
  have hnpos' : (0 : ℝ) < n := by positivity
  exact (div_lt_iff₀ hnpos').mp hn |>.le

/-- First phase: for every `a ∈ (0, 1)`, `0 < β < a / (1 - a)`, and sufficiently
small `δ > 0`, every monotone rule with `prob P > n^(-β)` admits a coalition of
size `≤ ⌊a * n⌋₊` achieving acceptance probability `> δ`. -/
theorem greedy_reaches_delta {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ0 : 0 < β) (hβ : β < a / (1 - a)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → (n : ℝ) ^ (-β) < prob P →
        ∃ S : Finset (Fin n), S.card ≤ ⌊a * (n : ℝ)⌋₊ ∧ δ < prob (Winner P S) := by
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  have hprod_lt1 : (1 - a) * (β + 1) < 1 := by
    have h := (lt_div_iff₀ h1ma).mp hβ
    linarith
  -- Choose c ∈ (0, 1) close to 1 so that (1 - a)^c * (β + 1) < 1.
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 - a) ^ t * (β + 1)) 1 :=
    (continuousAt_const_rpow h1ma.ne').mul continuousAt_const
  have hval1 : (1 - a) ^ (1 : ℝ) * (β + 1) < 1 := by simpa using hprod_lt1
  have hnhds := (hcont.eventually (gt_mem_nhds hval1))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  let η : ℝ := min (r / 2) (1 / 4)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let c : ℝ := 1 - η
  have hc_dist : dist c 1 < r := by
    rw [Real.dist_eq, show c - 1 = -η by dsimp only [c]; ring, abs_neg, abs_of_pos hη0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hc_lt1 : (1 - a) ^ c * (β + 1) < 1 := hball hc_dist
  -- Realize c = (1 - δ) / (1 + ε₀) with δ = ε₀ = η / (2 - η) ∈ (0, 1).
  let δ : ℝ := η / (2 - η)
  have hδ0 : 0 < δ := div_pos hη0 (by linarith)
  have hδ1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one (by linarith)]; linarith
  have hc_eq : (1 - δ) / (1 + δ) = c := by
    dsimp only [δ, c]
    field_simp [show (2 : ℝ) - η ≠ 0 by linarith]
    ring
  refine ⟨δ, hδ0, hδ1, ?_⟩
  let gap : ℝ := (1 - (1 - a) ^ c * (β + 1)) / 2
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  -- Choose a_hi > 1 - a with a_hi^c * (β + 1) ≤ 1 - gap.
  have hcont_base : ContinuousAt (fun x : ℝ ↦ x ^ c * (β + 1)) (1 - a) :=
    (continuousAt_rpow_const _ _ (Or.inl h1ma.ne')).mul continuousAt_const
  have hbase_nhds := hcont_base.eventually (gt_mem_nhds (show (1 - a) ^ c * (β + 1) < 1 - gap by
    dsimp only [gap]; linarith))
  rw [Metric.eventually_nhds_iff] at hbase_nhds
  obtain ⟨r₂, hr₂, hball₂⟩ := hbase_nhds
  -- Asymptotic conditions on n:
  have hlin := eventually_log_le_linear
    (show 0 < δ * (1 - a) / (4 * (β + 1)) by positivity)
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (1 : ℝ) (4 * (log (4 / (1 - δ)) + log (2 / (1 - a)) + 1) / gap) ≤ log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  -- Also need 2 * log ((β + 1) * log n) ≤ (gap / 4) * log n eventually.
  have hll : ∀ᶠ n : ℕ in atTop,
      2 * log ((β + 1) * log (n : ℝ)) ≤ (gap / 4) * log (n : ℝ) := by
    have h1 : Tendsto (fun n : ℕ ↦ (β + 1) * log (n : ℝ)) atTop atTop :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    have h2 : ∀ᶠ x : ℝ in atTop, 2 * log x ≤ (gap / (4 * (β + 1))) * x := by
      let γ := gap / (4 * (β + 1))
      have hγ : 0 < γ := by positivity
      filter_upwards [eventually_gt_atTop ((4 / γ) ^ 2)] with x hx
      have hxpos : 0 < x := lt_trans (by positivity) hx
      have hsqrt : log x ≤ 2 * √x := by
        have h := log_le_sub_one_of_pos (sqrt_pos.mpr hxpos)
        rw [log_sqrt hxpos.le] at h
        linarith
      have hroot : 4 / γ < √x := by
        rw [lt_sqrt (by positivity)]
        exact hx
      have hmul : 4 * √x ≤ γ * x := by
        have h1' : 4 ≤ γ * √x := by
          have := (div_lt_iff₀ hγ).mp hroot
          linarith
        nlinarith [sq_sqrt hxpos.le, sqrt_nonneg x]
      linarith
    filter_upwards [h1.eventually h2] with n hn
    have he : gap / (4 * (β + 1)) * ((β + 1) * log (n : ℝ)) = (gap / 4) * log (n : ℝ) := by
      field_simp [show (β + 1) ≠ 0 by linarith]
    linarith
  have hbase_ev : ∀ᶠ n : ℕ in atTop,
      (((n - ⌊a * (n : ℝ)⌋₊ : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * (β + 1) < 1 - gap := by
    filter_upwards [eventually_gt_atTop (⌈4 / r₂⌉₊ + ⌈2 / (1 - a)⌉₊ + 2)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk_le : (⌊a * (n : ℝ)⌋₊ : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (by positivity)
    have hk_gt : a * (n : ℝ) - 1 < (⌊a * (n : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor (a * (n : ℝ))
    have hk_lt_n : ⌊a * (n : ℝ)⌋₊ < n := by
      have : (⌊a * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) := hk_le.trans_lt (by nlinarith)
      exact_mod_cast this
    have hnk_cast : ((n - ⌊a * (n : ℝ)⌋₊ : ℕ) : ℝ) = (n : ℝ) - (⌊a * (n : ℝ)⌋₊ : ℝ) :=
      Nat.cast_sub hk_lt_n.le
    have hdiff : |(((n - ⌊a * (n : ℝ)⌋₊ : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) - (1 - a)| < r₂ := by
      rw [hnk_cast, abs_lt]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hrn : 4 / r₂ < (n : ℝ) := by
        have h1 : (⌈4 / r₂⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast (show ⌈4 / r₂⌉₊ < n by omega)
        exact (Nat.le_ceil _).trans_lt h1
      have h4 : 4 < r₂ * (n : ℝ) := by linarith only [(div_lt_iff₀ hr₂).mp hrn]
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn1]
        nlinarith only [hk_le, hk_gt, h4, ha0, ha1, hn_pos]
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn1]
        nlinarith only [hk_le, hk_gt, h4, ha0, ha1, hn_pos]
    exact hball₂ (by rwa [Real.dist_eq])
  filter_upwards [hlin, hlog_big, hll, hbase_ev,
    eventually_gt_atTop (⌈4 / (1 - a)⌉₊ + 2)] with n hlin_n hlog_n hll_n hbase_n hn_big
  intro P hm hprob
  let k := ⌊a * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn_ge1 : 1 ≤ log (n : ℝ) := (le_max_left _ _).trans hlog_n
  have hlogn_pos : 0 < log (n : ℝ) := by linarith only [hlogn_ge1]
  have hk_le_real : (k : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_lt_n : k < n := by
    have : (k : ℝ) < (n : ℝ) := hk_le_real.trans_lt (by nlinarith only [ha1, hn_pos])
    exact_mod_cast this
  have hnk_ge : ((1 - a) / 2) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_lt_n.le]
    nlinarith only [hk_le_real, h1ma, hn_pos]
  have hp0 : 0 < prob P := lt_trans (rpow_pos_of_pos hn_pos _) hprob
  have hD0_lt : log (1 / prob P) < β * log (n : ℝ) := by
    have h := log_lt_log (rpow_pos_of_pos hn_pos _) hprob
    rw [log_rpow hn_pos] at h
    rw [one_div, log_inv]
    linarith only [h]
  have hD0_nn : 0 ≤ log (1 / prob P) := by
    rw [one_div, log_inv]
    have hle1 : prob P ≤ 1 := prob_le P
    have := log_nonpos hp0.le hle1
    linarith only [this]
  have hsmall : 2 * (log (1 / prob P) + log (n : ℝ)) ≤ δ * ((n - k : ℕ) : ℝ) := by
    have h1 : 2 * (log (1 / prob P) + log (n : ℝ)) ≤ 2 * ((β + 1) * log (n : ℝ)) := by
      linarith only [hD0_lt]
    have h2 : 2 * ((β + 1) * log (n : ℝ)) ≤ (δ * (1 - a) / 2) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlin_n (show 0 ≤ 2 * (β + 1) by linarith only [hβ0])
      have he : 2 * (β + 1) * (δ * (1 - a) / (4 * (β + 1)) * (n : ℝ)) =
          (δ * (1 - a) / 2) * (n : ℝ) := by
        field_simp [show (β + 1) ≠ 0 by linarith only [hβ0]]
        ring
      linarith only [hmul, he]
    have h3 : (δ * (1 - a) / 2) * (n : ℝ) ≤ δ * ((n - k : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hnk_ge hδ0.le
      linarith only [this]
    linarith only [h1, h2, h3]
  have hD_ge : 1 ≤ log (1 / prob P) + log (n : ℝ) := by linarith only [hD0_nn, hlogn_ge1]
  let R := 2 * log (log (1 / prob P) + log (n : ℝ)) + log (4 / (1 - δ))
  have hR_le : R ≤ (gap / 2) * log (n : ℝ) := by
    have h1 : log (log (1 / prob P) + log (n : ℝ)) ≤ log ((β + 1) * log (n : ℝ)) :=
      log_le_log (by linarith only [hD_ge]) (by linarith only [hD0_lt])
    have h2 : log (4 / (1 - δ)) ≤ (gap / 4) * log (n : ℝ) := by
      have hmax := (le_max_right _ _).trans hlog_n
      have hmul := (div_le_iff₀ hgap).mp hmax
      have hpos2 : 0 ≤ log (2 / (1 - a)) := log_nonneg (by rw [one_le_div h1ma]; linarith only [ha0, ha1])
      linarith only [hmul, hpos2]
    dsimp only [R]
    linarith only [h1, hll_n, h2]
  have hA0_nn : 0 ≤ log (1 / prob P) + log (n : ℝ) - R := by
    have hgap_le : gap ≤ 1 / 2 := by
      dsimp only [gap]
      have hpos' : 0 ≤ (1 - a) ^ c * (β + 1) :=
        mul_nonneg (rpow_nonneg h1ma.le c) (by linarith only [hβ0])
      linarith only [hpos']
    nlinarith only [hD0_nn, hR_le, hgap_le, hlogn_pos]
  have hboost := greedy_coalition_boost (k := k) hm hp0 hδ0 hδ1 hδ0 hk_lt_n hsmall hD_ge hA0_nn
  rw [hc_eq] at hboost
  refine ⟨greedySet P k, by rw [greedySet_card P k hk_lt_n.le], ?_⟩
  rcases hboost with hwin | hcontr
  · exact hwin
  · exfalso
    have hμk_le : prob (Winner P (greedySet P k)) ≤ 1 := prob_le _
    have hμk_pos : 0 < prob (Winner P (greedySet P k)) :=
      hp0.trans_le (by simpa [greedySet, greedyFrom, winner_empty] using greedySet_prob_mono P (Nat.zero_le k))
    have hDk_nn : 0 ≤ log (1 / prob (Winner P (greedySet P k))) := by
      rw [one_div, log_inv]
      linarith only [log_nonpos hμk_pos.le hμk_le]
    have hlog_nk : log (n : ℝ) - log (2 / (1 - a)) ≤ log ((n - k : ℕ) : ℝ) := by
      have hpos_left : 0 < ((1 - a) / 2) * (n : ℝ) := mul_pos (by linarith only [h1ma]) hn_pos
      have hle := log_le_log hpos_left hnk_ge
      rw [log_mul (by linarith only [h1ma]) hn_pos.ne',
        show (1 - a) / 2 = (2 / (1 - a))⁻¹ by field_simp [h1ma.ne'], log_inv] at hle
      linarith only [hle]
    have hrhs_le : (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c *
        (log (1 / prob P) + log (n : ℝ) - R) ≤ (1 - gap) * log (n : ℝ) := by
      have hR_nn : 0 ≤ R := by
        have h1 : 0 ≤ log (log (1 / prob P) + log (n : ℝ)) := log_nonneg hD_ge
        have h2 : 0 ≤ log (4 / (1 - δ)) := log_nonneg (by
          rw [one_le_div (sub_pos.mpr hδ1)]; linarith only [hδ0, hδ1])
        dsimp only [R]; linarith only [h1, h2]
      have hbase_nn : 0 ≤ (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c :=
        rpow_nonneg (div_nonneg (by positivity) (by positivity)) c
      have hA0_le : log (1 / prob P) + log (n : ℝ) - R ≤ (β + 1) * log (n : ℝ) := by
        linarith only [hD0_lt, hR_nn]
      calc (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * (log (1 / prob P) + log (n : ℝ) - R)
          ≤ (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * ((β + 1) * log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hA0_le hbase_nn
        _ = ((((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * (β + 1)) * log (n : ℝ) := by ring
        _ ≤ (1 - gap) * log (n : ℝ) := mul_le_mul_of_nonneg_right hbase_n.le hlogn_pos.le
    have hlog2a : log (2 / (1 - a)) < (gap / 4) * log (n : ℝ) := by
      have hmax := (le_max_right _ _).trans hlog_n
      have hmul := (div_le_iff₀ hgap).mp hmax
      have hpos4 : 0 ≤ log (4 / (1 - δ)) := log_nonneg (by
        rw [one_le_div (sub_pos.mpr hδ1)]; linarith only [hδ0, hδ1])
      linarith only [hmul, hpos4]
    have hgl : 0 < gap * log (n : ℝ) := mul_pos hgap hlogn_pos
    change log (1 / prob (Winner P (greedySet P k))) + log ((n - k : ℕ) : ℝ) - R ≤
      (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * (log (1 / prob P) + log (n : ℝ) - R) at hcontr
    linarith only [hcontr, hDk_nn, hlog_nk, hR_le, hrhs_le, hlog2a, hgl]

/-- Second phase: once acceptance probability exceeds a fixed `δ > 0`, adding
`o(n)` more greedy voters pushes it past `1 - ε`. Combined with `greedy_reaches_delta`,
this gives full `1 - ε` amplification for every `a ∈ (0, 1)` and `β < a / (1 - a)`. -/
theorem greedy_reaches_one_minus_eps {a β ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ0 : 0 < β) (hβ : β < a / (1 - a)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → (n : ℝ) ^ (-β) < prob P →
      ∃ S : Finset (Fin n), S.card ≤ ⌊a * (n : ℝ)⌋₊ ∧ 1 - ε < prob (Winner P S) := by
  -- Choose a₁ ∈ (0, a) still satisfying β < a₁ / (1 - a₁).
  have hcont : ContinuousAt (fun x : ℝ ↦ x / (1 - x)) a :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr ha1.ne')
  have hnhds := hcont.eventually (lt_mem_nhds hβ)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  let a₁ : ℝ := a - min (a / 2) (r / 2)
  have ha₁_lt_a : a₁ < a := by
    dsimp only [a₁]; linarith [lt_min (show 0 < a / 2 by positivity) (show 0 < r / 2 by positivity)]
  have ha₁_pos : 0 < a₁ := by
    dsimp only [a₁]; linarith [min_le_left (a / 2) (r / 2)]
  have ha₁_lt1 : a₁ < 1 := ha₁_lt_a.trans ha1
  have hβ₁ : β < a₁ / (1 - a₁) := by
    apply hball
    rw [Real.dist_eq, show a₁ - a = -min (a / 2) (r / 2) by dsimp only [a₁]; ring,
      abs_neg, abs_of_pos (lt_min (by positivity) (by positivity))]
    exact (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨δ, hδ0, hδ1, hphase1⟩ := greedy_reaches_delta ha₁_pos ha₁_lt1 hβ0 hβ₁
  let margin : ℝ := a - a₁
  have hmargin : 0 < margin := sub_pos.mpr ha₁_lt_a
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  -- In phase 2, while μ ∈ (δ, 1 - ε], each greedy step adds at least (δ * ε / 4) * log n / n.
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (4 * log (4 / (ε * (1 - a)))) (8 / (δ * ε * margin)) ≤ log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hll : ∀ᶠ n : ℕ in atTop,
      2 * log (2 * log (n : ℝ)) ≤ (1 / 4) * log (n : ℝ) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * log (n : ℝ)) atTop atTop :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    have h2 : ∀ᶠ x : ℝ in atTop, 2 * log x ≤ (1 / 8) * x := by
      filter_upwards [eventually_gt_atTop ((32 : ℝ) ^ 2)] with x hx
      have hxpos : 0 < x := lt_trans (by positivity) hx
      have hsqrt : log x ≤ 2 * √x := by
        have h := log_le_sub_one_of_pos (sqrt_pos.mpr hxpos)
        rw [log_sqrt hxpos.le] at h
        linarith
      have hroot : (32 : ℝ) < √x := by rw [lt_sqrt (by norm_num)]; exact hx
      nlinarith [sq_sqrt hxpos.le, sqrt_nonneg x]
    filter_upwards [h1.eventually h2] with n hn
    linarith
  filter_upwards [hphase1, hlog_big, hll,
    eventually_gt_atTop (⌈4 / margin⌉₊ + ⌈4 / (1 - a)⌉₊ + 4)] with n hp1 hlogn hlln hnbig
  intro P hm hprob
  obtain ⟨S₀, hS₀_card, hS₀_prob⟩ := hp1 P hm hprob
  let k_tot := ⌊a * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk_le_real : (k_tot : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_gt : a * (n : ℝ) - 1 < (k_tot : ℝ) := Nat.sub_one_lt_floor (a * (n : ℝ))
  have hS₀_le_real : (S₀.card : ℝ) ≤ a₁ * (n : ℝ) :=
    (Nat.cast_le.mpr hS₀_card).trans (Nat.floor_le (by positivity))
  have h4_margin : 4 < margin * (n : ℝ) := by
    have hmn : 4 / margin < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (show ⌈4 / margin⌉₊ < n by omega))
    linarith only [(div_lt_iff₀ hmargin).mp hmn]
  have hS₀_le_ktot : S₀.card ≤ k_tot := by
    have : (S₀.card : ℝ) < (k_tot : ℝ) := by
      dsimp only [margin] at h4_margin
      linarith only [hS₀_le_real, hk_gt, h4_margin]
    exact_mod_cast this.le
  have hsteps_ge : (margin / 2) * (n : ℝ) ≤ ((k_tot - S₀.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub hS₀_le_ktot]
    dsimp only [margin] at h4_margin ⊢
    linarith only [hS₀_le_real, hk_gt, h4_margin]
  have hktot_lt_n : k_tot < n := by
    have : (k_tot : ℝ) < (n : ℝ) := hk_le_real.trans_lt (by nlinarith only [ha1, hn_pos])
    exact_mod_cast this
  let r_steps := k_tot - S₀.card
  refine ⟨greedyFrom P S₀ r_steps, ?_, ?_⟩
  · rw [greedyFrom_card P S₀ r_steps (by omega)]
    omega
  · by_contra hle
    push Not at hle
    have hlogn_pos : 0 < log (n : ℝ) := by
      have h8 := (le_max_right _ _).trans hlogn
      have : (0 : ℝ) < 8 / (δ * ε * margin) := by positivity
      linarith only [h8, this]
    have hstep_inc : ∀ t : ℕ, t < r_steps →
        prob (Winner P (greedyFrom P S₀ t)) + (δ * ε / 2) * (log (n : ℝ) / (n : ℝ)) ≤
          prob (Winner P (greedyFrom P S₀ (t + 1))) := by
      intro t ht
      let S := greedyFrom P S₀ t
      let Q := Winner P S
      let μ := prob Q
      let μ' := prob (Winner P (greedyFrom P S₀ (t + 1)))
      have hS_card : S.card = S₀.card + t := greedyFrom_card P S₀ t (by omega)
      have hQmono : Monotone Q := winner_mono hm S
      have hμ_gt_δ : δ < μ := hS₀_prob.trans_le (greedyFrom_prob_mono P S₀ (Nat.zero_le t))
      have hμ_pos : 0 < μ := hδ0.trans hμ_gt_δ
      have hμ_le : μ ≤ 1 - ε := (greedyFrom_prob_mono P S₀ ht.le).trans hle
      have hμ_lt1 : μ < 1 := by linarith only [hμ_le, hε0]
      have hdummy : ∀ i ∈ S, prob (Winner Q {i}) = μ := by
        intro i hi
        have hjoin : Winner Q {i} = Q := by
          dsimp only [Q]; rw [winner_join]; congr 1; ext x; simp [hi]
        rw [hjoin]
      have hmax : ∀ j ∉ S, prob (Winner Q {j}) ≤ μ' := fun j hj ↦
        greedyFrom_step_max P S₀ (by omega) hj
      have hμ'_gt : μ < μ' := by
        have hB := gainSum_pos hQmono hμ_pos hμ_lt1
        obtain ⟨j, _, hj_pos⟩ : ∃ i ∈ (univ : Finset (Fin n)),
            0 < (prob (Winner Q {i}) - μ) / μ := by
          by_contra hall
          push Not at hall
          have hle' : gainSum Q ≤ 0 := sum_nonpos hall
          linarith only [hB, hle']
        have hj_notS : j ∉ S := by
          intro hjS; rw [hdummy j hjS, sub_self, zero_div] at hj_pos; linarith only [hj_pos]
        have hj_gt : μ < prob (Winner Q {j}) := by
          have h := mul_pos hj_pos hμ_pos
          rw [div_mul_cancel₀ _ hμ_pos.ne'] at h; linarith only [h]
        exact hj_gt.trans_le (hmax j hj_notS)
      let Δ := (μ' - μ) / μ
      have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hμ'_gt) hμ_pos
      have hcap : ∀ i ∉ S, prob (Winner Q {i}) - μ ≤ μ * Δ := by
        intro i hi
        have heq : μ * Δ = μ' - μ := by dsimp only [Δ]; field_simp [hμ_pos.ne']
        linarith only [hmax i hi, heq]
      let m : ℝ := (n - S.card : ℕ)
      have hm_ge : (1 - a) * (n : ℝ) ≤ m := by
        dsimp only [m]
        rw [hS_card, Nat.cast_sub (by omega)]
        have : ((S₀.card + t : ℕ) : ℝ) ≤ (k_tot : ℝ) := by
          exact_mod_cast (show S₀.card + t ≤ k_tot by omega)
        linarith only [this, hk_le_real]
      have hm_le_n : m ≤ (n : ℝ) := by
        dsimp only [m]; exact_mod_cast (show n - S.card ≤ n by omega)
      have hm_pos : 0 < m := lt_of_lt_of_le (mul_pos h1ma hn_pos) hm_ge
      have hΔ_ge : (ε / 2) * (log (n : ℝ) / m) ≤ Δ := by
        let u := 2 * log (n : ℝ) / m
        by_cases hcase : u ≤ Δ
        · have h1 : (ε / 2) * (log (n : ℝ) / m) ≤ u := by
            have hu_eq : u = 2 * (log (n : ℝ) / m) := by dsimp only [u]; ring
            rw [hu_eq]
            exact mul_le_mul_of_nonneg_right (by linarith only [hε1])
              (div_nonneg hlogn_pos.le hm_pos.le)
          exact h1.trans hcase
        · push Not at hcase
          have hfs := (falik_samorodnitsky_active hQmono hμ_pos hμ_lt1 S hdummy hΔ_pos hcap).2
          have hsq : m * Δ ^ 2 ≤ 4 * log (n : ℝ) ^ 2 / m := by
            have h1 : Δ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hΔ_pos.le hcase.le 2
            have h2 : m * u ^ 2 = 4 * log (n : ℝ) ^ 2 / m := by
              dsimp only [u]; field_simp [hm_pos.ne']; ring
            exact (mul_le_mul_of_nonneg_left h1 hm_pos.le).trans_eq h2
          have hD_nn : 0 ≤ log (1 / μ) := (log_pos ((one_lt_div hμ_pos).mpr hμ_lt1)).le
          have h4log2_pos : 0 < 4 * log (n : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hlogn_pos)
          have h4log2m_pos : 0 < 4 * log (n : ℝ) ^ 2 / m := div_pos h4log2_pos hm_pos
          have hmΔ2_pos : 0 < m * Δ ^ 2 := mul_pos hm_pos (sq_pos_of_pos hΔ_pos)
          have hratio : ε * (1 - a) * (n : ℝ) / (4 * log (n : ℝ) ^ 2) ≤
              (1 - μ) / (m * Δ ^ 2) := by
            calc ε * (1 - a) * (n : ℝ) / (4 * log (n : ℝ) ^ 2)
                ≤ ε * m / (4 * log (n : ℝ) ^ 2) := by
                  apply div_le_div_of_nonneg_right _ h4log2_pos.le
                  have := mul_le_mul_of_nonneg_left hm_ge hε0.le
                  linarith only [this]
              _ = ε / (4 * log (n : ℝ) ^ 2 / m) := by field_simp [hm_pos.ne', hlogn_pos.ne']
              _ ≤ (1 - μ) / (4 * log (n : ℝ) ^ 2 / m) :=
                  div_le_div_of_nonneg_right (by linarith only [hμ_le]) h4log2m_pos.le
              _ ≤ (1 - μ) / (m * Δ ^ 2) :=
                  div_le_div_of_nonneg_left (sub_pos.mpr hμ_lt1).le hmΔ2_pos hsq
          have hlog_ge := log_le_log (div_pos (mul_pos (mul_pos hε0 h1ma) hn_pos) h4log2_pos) hratio
          have hlog_rew : log (ε * (1 - a) * (n : ℝ) / (4 * log (n : ℝ) ^ 2)) =
              log (n : ℝ) - 2 * log (2 * log (n : ℝ)) - log (4 / (ε * (1 - a))) + 2 * log 2 := by
            have h2log_pos : 0 < 2 * log (n : ℝ) := mul_pos (by norm_num) hlogn_pos
            have h4ε_pos : 0 < 4 / (ε * (1 - a)) := div_pos (by norm_num) (mul_pos hε0 h1ma)
            have he : ε * (1 - a) * (n : ℝ) / (4 * log (n : ℝ) ^ 2) =
                ((n : ℝ) * 4) / ((2 * log (n : ℝ)) ^ 2 * (4 / (ε * (1 - a)))) := by
              field_simp [hε0.ne', h1ma.ne', hlogn_pos.ne']
              ring
            rw [he, log_div (mul_pos hn_pos (by norm_num)).ne'
                (mul_pos (sq_pos_of_pos h2log_pos) h4ε_pos).ne',
              log_mul hn_pos.ne' (by norm_num),
              log_mul (sq_pos_of_pos h2log_pos).ne' h4ε_pos.ne', log_pow,
              show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
            ring
          rw [hlog_rew] at hlog_ge
          have hlog4_le : log (4 / (ε * (1 - a))) ≤ (1 / 4) * log (n : ℝ) := by
            have := (le_max_left _ _).trans hlogn
            linarith only [this]
          have hlog2_nn : 0 ≤ log 2 := (log_pos (by norm_num)).le
          have hinner : (1 / 2) * log (n : ℝ) ≤
              2 + log (1 / μ) + log ((1 - μ) / (m * Δ ^ 2)) := by
            linarith only [hlog_ge, hlln, hlog4_le, hlog2_nn, hD_nn]
          have hmΔ : ε * ((1 / 2) * log (n : ℝ)) ≤ m * Δ := by
            have h1 : ε * ((1 / 2) * log (n : ℝ)) ≤ (1 - μ) * ((1 / 2) * log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hμ_le]) (by linarith only [hlogn_pos])
            have h2 : (1 - μ) * ((1 / 2) * log (n : ℝ)) ≤
                (1 - μ) * (2 + log (1 / μ) + log ((1 - μ) / (m * Δ ^ 2))) :=
              mul_le_mul_of_nonneg_left hinner (sub_pos.mpr hμ_lt1).le
            exact (h1.trans h2).trans hfs
          rw [mul_div_assoc', div_le_iff₀ hm_pos]
          linarith only [hmΔ]
      have hinc1 : (δ * ε / 2) * (log (n : ℝ) / (n : ℝ)) ≤ μ * Δ := by
        have h1 : log (n : ℝ) / (n : ℝ) ≤ log (n : ℝ) / m :=
          div_le_div_of_nonneg_left hlogn_pos.le hm_pos hm_le_n
        have h2 : (ε / 2) * (log (n : ℝ) / (n : ℝ)) ≤ Δ :=
          (mul_le_mul_of_nonneg_left h1 (by linarith only [hε0])).trans hΔ_ge
        have h3 := mul_le_mul_of_nonneg_right hμ_gt_δ.le
          (mul_nonneg (by linarith only [hε0]) (div_nonneg hlogn_pos.le hn_pos.le))
        have h4 := mul_le_mul_of_nonneg_left h2 hμ_pos.le
        linarith only [h3, h4]
      have heq : μ' = μ + μ * Δ := by dsimp only [Δ]; field_simp [hμ_pos.ne']; ring
      linarith only [hinc1, heq]
    have hlinear : ∀ t : ℕ, t ≤ r_steps →
        prob (Winner P (greedyFrom P S₀ 0)) + (t : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) ≤
          prob (Winner P (greedyFrom P S₀ t)) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := ih (Nat.le_of_succ_le ht)
        have h2 := hstep_inc t ht
        push_cast
        linarith only [h1, h2]
    have hfinal := hlinear r_steps le_rfl
    have hG0_nn : 0 ≤ prob (Winner P (greedyFrom P S₀ 0)) := prob_nn _
    have hGr_le1 : prob (Winner P (greedyFrom P S₀ r_steps)) ≤ 1 := prob_le _
    have h8 := (le_max_right _ _).trans hlogn
    have hprod_big : 2 ≤ (r_steps : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) := by
      have h1 : (margin / 2) * (n : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) ≤
          (r_steps : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hsteps_ge
          (mul_nonneg (by positivity) (div_nonneg hlogn_pos.le hn_pos.le))
      have h2 : (margin / 2) * (n : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) =
          (δ * ε * margin / 4) * log (n : ℝ) := by
        field_simp [hn_pos.ne']
        ring
      have h3 : 2 ≤ (δ * ε * margin / 4) * log (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ δ * ε * margin / 4)
        have he : (δ * ε * margin / 4) * (8 / (δ * ε * margin)) = 2 := by
          field_simp [hδ0.ne', hε0.ne', hmargin.ne']
          ring
        linarith only [hmul, he]
      linarith only [h1, h2, h3]
    linarith only [hfinal, hG0_nn, hGr_le1, hprod_big]

/-- Unconditional exclusion of Bourgain P358 for every fixed density exponent `β < 1 / 9`,
valid for arbitrary (not necessarily monotone) Boolean rules via `compression`. -/
theorem no_p358_beta_lt_one_ninth {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 9)
    (f : ∀ n : ℕ, (Fin n → Bool) → Bool) (N₀ : ℕ)
    (hd : ∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ (-β) < expectation (f n) ∧ expectation (f n) ≤ 1 / 2) :
    ¬ (∀ c : ℝ, 0 < c → ∃ Nc : ℕ, ∀ n : ℕ, Nc ≤ n →
      ∀ S : Finset (Fin n), S.card = n / 10 → Iplus (f n) S < c) := by
  intro hsmall
  have hamp := greedy_reaches_one_minus_eps
    (a := 1 / 10) (β := β) (ε := 1 / 4)
    (by norm_num) (by norm_num) hβ0 (by linarith) (by norm_num) (by norm_num)
  obtain ⟨Nc, hNc⟩ := hsmall (1 / 4) (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop,
      (∀ P : V n → Prop, Monotone P → (n : ℝ) ^ (-β) < prob P →
        ∃ S : Finset (Fin n), S.card ≤ ⌊(1 / 10 : ℝ) * (n : ℝ)⌋₊ ∧ (1 : ℝ) - 1 / 4 < prob (Winner P S)) ∧
      N₀ ≤ n ∧ Nc ≤ n := by
    filter_upwards [hamp, eventually_ge_atTop N₀, eventually_ge_atTop Nc] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨n, h1, h2, h3⟩ := hev.exists
  obtain ⟨P, hPmono, hPprob, hPwin⟩ := compression (accepts (f n))
  have hexp_eq : expectation (f n) = prob P := by rw [hPprob, prob_accepts]
  have hPden : (n : ℝ) ^ (-β) < prob P := by rw [← hexp_eq]; exact (hd n h2).1
  obtain ⟨S, hScard, hSprob⟩ := h1 P hPmono hPden
  have hS_le : S.card ≤ n / 10 := by
    have hfloor : ⌊(1 / 10 : ℝ) * (n : ℝ)⌋₊ = n / 10 := by
      rw [one_div, inv_mul_eq_div]
      exact Nat.floor_div_eq_div (K := ℝ) n 10
    rwa [hfloor] at hScard
  have hdiv_le : n / 10 ≤ n := Nat.div_le_self n 10
  have hrem_ge : n / 10 - S.card ≤ (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hrem_ge
  let S' := S ∪ T
  have hdisj : Disjoint S T := disjoint_of_subset_right hTsub disjoint_sdiff_self_right
  have hS'_card : S'.card = n / 10 := by
    rw [card_union_of_disjoint hdisj, hTcard]
    omega
  have hS'_prob : (1 : ℝ) - 1 / 4 < prob (Winner (accepts (f n)) S') := by
    have hpad : prob (Winner P S) ≤ prob (Winner P S') := pad subset_union_left P
    exact hSprob.trans_le (hpad.trans (hPwin S'))
  have hIplus : Iplus (f n) S' < 1 / 4 := hNc n h3 S' hS'_card
  have hIeq : Iplus (f n) S' = prob (Winner (accepts (f n)) S') - expectation (f n) := by
    rw [winner_iff]; ring
  have hle_half : expectation (f n) ≤ 1 / 2 := (hd n h2).2
  linarith only [hS'_prob, hIplus, hIeq, hle_half]

end P358.Rate
end
