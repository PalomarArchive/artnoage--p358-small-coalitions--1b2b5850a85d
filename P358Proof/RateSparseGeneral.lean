module

public import P358Proof.RateSparseLimit

@[expose] public section


/-!
# Arbitrary-fraction coalition amplification and optimal density obstruction

Derives the full arbitrary-fraction coalition implication (`0 < α, ε < 1 and β > 0`,
every Boolean function `f : (Fin n → Bool) → Bool` with `expectation f ≥ n ^ (-β)`
admits a coalition `S` of exact size `⌊α * n⌋₊` with `1 - ε < Iplus f S + expectation f`)
from the single fixed-scale hypothesis `P358.SparseLimit.FixedStep @F`, and deduces
`¬ OMA.S_bourgain_p358.OptimalDensityPolynomialPossibility`.
-/


noncomputable section

namespace P358.SparseGeneral

open Real Filter Finset P358.Reduction P358.Rate OMA.S_bourgain_p358

/-- Generalized logarithmic slope `a * log n / n` for stage-1 regular projection. -/
private def genSlope (a : ℝ) (n : ℕ) : ℝ :=
  a * log (n : ℝ) / (n : ℝ)

/-- At slope `a * log n / n`, every group of size at most `√n` has log gain at most one
for all sufficiently large `n`. -/
private lemma genSlope_scale {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, genSlope a n * √(n : ℝ) ≤ 1 := by
  have ht := (log_power_small 1 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / a by positivity))
  filter_upwards [ht, eventually_gt_atTop 0] with n h hn
  have hn' : 0 < (n : ℝ) := by positivity
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at h
  have hh := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
  unfold genSlope
  rw [div_mul_eq_mul_div, div_le_iff₀ hn', one_mul]
  calc
    a * log (n : ℝ) * √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hh]) (sqrt_nonneg _)
    _ = (n : ℝ) := Real.mul_self_sqrt hn'.le

/-- A controlled projection at slope `a * log n / n` has total relative singleton gain
at most `(a * exp 1) * log n` whenever `genSlope a n * √n ≤ 1`. -/
private lemma genSlope_gain_cap {n : ℕ} {P : V n → Prop} {a : ℝ} (hn : 0 < n)
    (hp : 0 < prob P) (hc : Controlled P (genSlope a n))
    (hs : 0 ≤ genSlope a n) (hu : genSlope a n * √(n : ℝ) ≤ 1) :
    gainSum P ≤ (a * exp 1) * log (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hroot : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hle : genSlope a n ≤ 1 := (le_mul_of_one_le_right hs hroot).trans hu
  have hp' : 0 < prob (Winner P ∅) := by rwa [winner_empty]
  have hc' : Controlled (Winner P ∅) (genSlope a n) := by rwa [winner_empty]
  calc
    gainSum P ≤ genSlope a n * (n : ℝ) * exp (genSlope a n) := by
      simpa only [winner_empty, card_empty, Nat.cast_zero, sub_zero] using
        remaining_gains hp' hc'
    _ ≤ genSlope a n * (n : ℝ) * exp 1 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hle)
      (mul_nonneg hs hn'.le)
    _ = (a * exp 1) * log (n : ℝ) := by
      rw [genSlope, div_mul_cancel₀ _ hn'.ne']
      ring

/-- Stage-1 budget identity: `exp (-((2β/α) * log n / n) * ((α/2) * n)) = n ^ (-β)`. -/
private lemma genSlope_budget {α β : ℝ} {n : ℕ} (hα : 0 < α) (hn : 0 < n) :
    exp (-(genSlope (2 * β / α) n * ((α / 2) * (n : ℝ)))) = (n : ℝ) ^ (-β) := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hn']
  unfold genSlope
  congr 1
  field_simp [hα.ne', hn'.ne']

/-- Monotone arbitrary-fraction coalition amplification from `FixedStep`. -/
theorem monotone_arbitrary_fraction
    (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : P358.SparseLimit.FixedStep @F)
    {α β ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → (n : ℝ) ^ (-β) ≤ prob P →
      ∃ S : Finset (Fin n), S.card ≤ ⌊α * (n : ℝ)⌋₊ ∧ 1 - ε < prob (Winner P S) := by
  let a₂ : ℝ := α / 3
  have ha₂0 : 0 < a₂ := by dsimp only [a₂]; positivity
  have ha₂1 : a₂ < 1 := by dsimp only [a₂]; linarith
  let c : ℝ := α / 6
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hc_lt : c < a₂ / (1 - a₂) := by
    rw [lt_div_iff₀ (sub_pos.mpr ha₂1)]
    dsimp only [a₂, c]
    nlinarith only [hα0, hα1]
  let a : ℝ := 2 * β / α
  have ha0 : 0 < a := by dsimp only [a]; positivity
  let b : ℝ := a * exp 1
  have hb0 : 0 < b := by dsimp only [b]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (100 * b / c)
  have hsteps := (eventually_all_finset (range (J + 1))).mpr
    (fun j _ ↦ h c β b hc0 hβ0 hb0 j)
  have hboost := greedy_reaches_one_minus_eps ha₂0 ha₂1 hc0 hc_lt hε0 hε1
  filter_upwards [hboost, hsteps, genSlope_scale ha0, eventually_gt_atTop 0,
    eventually_log.eventually (eventually_ge_atTop (4 / c)),
    eventually_gt_atTop ⌈6 / α⌉₊] with n hgreedy hall hu hn hlog hnbig
  intro P hm hp
  have hn' : 0 < (n : ℝ) := by positivity
  have hlog' : 0 < log (n : ℝ) := lt_of_lt_of_le (by positivity) hlog
  have h4c : 4 ≤ c * log (n : ℝ) := by
    have := (div_le_iff₀ hc0).mp hlog
    linarith only [this]
  have hr : 0 < genSlope a n := by unfold genSlope; positivity
  have hbud : exp (-(genSlope a n * ((α / 2) * (n : ℝ)))) ≤ prob P := by
    dsimp only [a]
    rw [genSlope_budget hα0 hn]
    exact hp
  obtain ⟨S₁, hS₁_card, hS₁_prob, hS₁_ctrl⟩ := regular_projection P hr hbud
  let Q : V n → Prop := Winner P S₁
  have hQ_mono : Monotone Q := winner_mono hm S₁
  have hQ_ge : (n : ℝ) ^ (-β) ≤ prob Q := hp.trans hS₁_prob
  have hpQ : 0 < prob Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hn' (-β)) hQ_ge
  have hQ_gt : (n : ℝ) ^ (-c) < prob Q := by
    by_contra! hle
    have hlo : c * log (n : ℝ) ≤ log (1 / prob Q) := by
      have hh := log_le_log hpQ hle
      rw [Real.log_rpow hn'] at hh
      rw [one_div, log_inv]
      linarith only [hh]
    have hhi : log (1 / prob Q) ≤ β * log (n : ℝ) := by
      have hh := log_le_log (Real.rpow_pos_of_pos hn' (-β)) hQ_ge
      rw [Real.log_rpow hn'] at hh
      rw [one_div, log_inv]
      linarith only [hh]
    have hs : 0 ≤ genSlope a n := hr.le
    have hcap : gainSum Q ≤ b * log (n : ℝ) :=
      genSlope_gain_cap hn hpQ hS₁_ctrl hs hu
    refine P358.SparseLimit.too_many_steps (F := F Q) hc0 hb0 hJ hlog' hpQ
      (h4c.trans hlo) hlo hcap ?_
    intro j hj
    refine hall j hj Q hQ_mono hpQ hlo hhi hcap ?_
    intro T hT
    rw [div_le_iff₀ hpQ, mul_comm (exp 1)]
    exact (hS₁_ctrl T).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hT hs).trans hu)) hpQ.le)
  obtain ⟨S₂, hS₂_card, hS₂_win⟩ := hgreedy Q hQ_mono hQ_gt
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · have hS₂_real : (S₂.card : ℝ) ≤ (α / 3) * (n : ℝ) :=
      (Nat.cast_le.mpr hS₂_card).trans (Nat.floor_le (by positivity))
    have h6 : 6 < α * (n : ℝ) := by
      have hceil : 6 / α < (n : ℝ) :=
        (Nat.le_ceil (6 / α)).trans_lt (by exact_mod_cast hnbig)
      linarith only [(div_lt_iff₀ hα0).mp hceil]
    have hunion_real : ((S₁ ∪ S₂).card : ℝ) ≤ (⌊α * (n : ℝ)⌋₊ : ℝ) := by
      have hcard : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
        exact_mod_cast card_union_le S₁ S₂
      have hfl : α * (n : ℝ) - 1 < (⌊α * (n : ℝ)⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor (α * (n : ℝ))
      linarith only [hcard, hS₁_card, hS₂_real, h6, hfl]
    exact_mod_cast hunion_real
  · rwa [← winner_join]

/-- Arbitrary-fraction coalition amplification for ANY (not necessarily monotone)
Boolean function `f : (Fin n → Bool) → Bool`, via monotone compression and padding. -/
theorem arbitrary_fraction
    (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : P358.SparseLimit.FixedStep @F)
    {α β ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = ⌊α * (n : ℝ)⌋₊ ∧
        1 - ε < Iplus f S + expectation f := by
  filter_upwards [monotone_arbitrary_fraction F h hα0 hα1 hβ0 hε0 hε1] with n hn f hf
  obtain ⟨P, hPmono, hPprob, hPwin⟩ := compression (accepts f)
  have hPden : (n : ℝ) ^ (-β) ≤ prob P := by
    rw [hPprob, prob_accepts]
    exact hf
  obtain ⟨S₀, hS₀_card, hS₀_win⟩ := hn P hPmono hPden
  have hfloor_le : ⌊α * (n : ℝ)⌋₊ ≤ n := by
    have h1 : (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg n) hα1.le)
    exact_mod_cast h1
  obtain ⟨S, hS₀S, _, hScard⟩ :=
    exists_subsuperset_card_eq (subset_univ S₀) hS₀_card (by simpa using hfloor_le)
  refine ⟨S, hScard, ?_⟩
  have hwin : 1 - ε < prob (Winner (accepts f) S) :=
    hS₀_win.trans_le ((pad hS₀S P).trans (hPwin S))
  rw [winner_iff] at hwin
  linarith only [hwin]

/-- Quantitative negation of `NoInfluentialCoalition` for every inverse-polynomial density
and every tolerance `α < 1 / 2`, margin `δ ∈ (0, 1 / 2)`. -/
theorem no_small_coalition_of_poly_density
    (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : P358.SparseLimit.FixedStep @F)
    {α δ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) ≤ expectation f →
      expectation f ≤ 1 / 2 →
      ¬ NoInfluentialCoalition f α δ := by
  have ha0 : 0 < 1 / 2 - δ := by linarith
  have ha1 : 1 / 2 - δ < 1 := by linarith
  have hε0 : 0 < 1 / 2 - α := by linarith
  have hε1 : 1 / 2 - α < 1 := by linarith
  filter_upwards [arbitrary_fraction F h ha0 ha1 hβ0 hε0 hε1] with n hn f hden hhalf hno
  obtain ⟨S, hScard, hwin⟩ := hn f hden
  have hSle : (S.card : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) := by
    rw [hScard]
    exact Nat.floor_le (by positivity)
  have hI : Iplus f S < α := hno S hSle
  linarith only [hwin, hI, hhalf]

/-- `FixedStep` rules out the polynomial-density possibility of Question 2.1. -/
theorem no_optimal_density_polynomial_possibility
    (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : P358.SparseLimit.FixedStep @F) :
    ¬ OptimalDensityPolynomialPossibility := by
  intro hopt
  obtain ⟨β, hβ, N₀, hN₀⟩ := hopt (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hno := no_small_coalition_of_poly_density F h
    (α := 1 / 4) (δ := 1 / 4) (β := β)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ
  obtain ⟨n, h1, h2⟩ := (hno.and (eventually_ge_atTop N₀)).exists
  obtain ⟨f, hden, hhalf, hcoal⟩ := hN₀ n h2
  exact h1 f hden.le hhalf.le hcoal

end P358.SparseGeneral

end
