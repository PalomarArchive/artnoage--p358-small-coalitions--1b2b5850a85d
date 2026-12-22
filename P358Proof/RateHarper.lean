module

public import P358Proof.RatePacking

@[expose] public section


/-!
# Double-Harper universal logarithmic rate bound (`RateHarper.lean`)

Formalizes the elementary double-Harper upper bound and exact corner cases for
inequality (1) from `bourgain/P358/Rate.md`, importing only `RatePacking`:

* `P358.harper_one_step`: the 1-dimensional induction step for Harper's
  edge-isoperimetric inequality on `{0,1}^n`.
* `P358.harper_singleton_gain_sum`: Harper's edge-isoperimetric inequality on
  `Fin n → Bool` in singleton-gain form for monotone predicates:
  `-(μ * log μ) ≤ log 2 * ∑ i, (J_{i} - μ)`.
* `P358.harper_complement_singleton_gain_sum`: applying Harper to the dual
  monotone predicate yields `-((1 - μ) * log (1 - μ)) ≤ log 2 * ∑ i, (J_{i} - μ)`.
* `P358.singleton_gain_sum_le_log_sum`: concavity of `log (1 + x)` on
  `[0, exp s - 1]` yields
  `(s / (exp s - 1)) * ∑ i, (J_{i} - μ) / μ ≤ ∑ i, log (J_{i} / μ)`.
* `P358.double_harper_influence_bound` and `P358.double_harper_rate_bound`:
  for any monotone `P` with `0 < μ`, `0 < s ≤ log 2`, `s ≤ D = log (1 / μ)`,
  and `J_{i} ≤ μ * exp s` for every singleton `i`,
  `D * (-log (1 - exp (-s))) ≤ (1 + log (D / s)) * n * s`.
* `P358.sharp_corner_rate_eq_D_log_sum`, `P358.sharp_corner_rate_eq_D`,
  `P358.sharp_corner_rate_eq_log_two_log_sum`, and
  `P358.sharp_corner_rate_eq_log_two`:
  the exact constant-1 sharp corners `s = D` and `s = log 2`.
-/

namespace P358

noncomputable section

open scoped Classical
open Finset

/-! ## Part 1. Elementary convexity/concavity lemmas (no calculus imports) -/

private lemma exp_convex_comb {u v t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp ((1 - t) * u + t * v) ≤ (1 - t) * Real.exp u + t * Real.exp v := by
  set x₀ : ℝ := (1 - t) * u + t * v
  have h1 : Real.exp x₀ * (1 + (u - x₀)) ≤ Real.exp u := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u - x₀)) (Real.exp_pos x₀).le
    rw [← Real.exp_add] at h
    have harg : x₀ + (u - x₀) = u := by ring
    rw [harg] at h
    linarith
  have h2 : Real.exp x₀ * (1 + (v - x₀)) ≤ Real.exp v := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - x₀)) (Real.exp_pos x₀).le
    rw [← Real.exp_add] at h
    have harg : x₀ + (v - x₀) = v := by ring
    rw [harg] at h
    linarith
  have hcomb :=
    add_le_add
      (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left h2 ht0)
  have hsimp :
      (1 - t) * (Real.exp x₀ * (1 + (u - x₀))) + t * (Real.exp x₀ * (1 + (v - x₀))) =
        Real.exp x₀ := by
    dsimp only [x₀]
    ring
  linarith

private lemma log_concave_comb {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.log a + t * Real.log b ≤ Real.log ((1 - t) * a + t * b) := by
  set x₀ : ℝ := (1 - t) * a + t * b
  have hx₀ : 0 < x₀ := by
    by_cases h0 : t = 0
    · subst h0; simpa [x₀] using ha
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      have h1 : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) ha.le
      have h2 : 0 < t * b := mul_pos ht_pos hb
      dsimp only [x₀]; linarith
  have h1 : Real.log a - Real.log x₀ ≤ a / x₀ - 1 := by
    rw [← Real.log_div ha.ne' hx₀.ne']
    exact Real.log_le_sub_one_of_pos (div_pos ha hx₀)
  have h2 : Real.log b - Real.log x₀ ≤ b / x₀ - 1 := by
    rw [← Real.log_div hb.ne' hx₀.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb hx₀)
  have hcomb :=
    add_le_add
      (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left h2 ht0)
  have hrhs : (1 - t) * (a / x₀ - 1) + t * (b / x₀ - 1) = 0 := by
    field_simp [hx₀.ne']
    dsimp only [x₀]
    ring
  linarith

private lemma neg_mul_log_tangent {x x₀ : ℝ} (hx : 0 ≤ x) (hx₀ : 0 < x₀) :
    -(x * Real.log x) ≤ -(x₀ * Real.log x₀) - (1 + Real.log x₀) * (x - x₀) := by
  by_cases h0 : x = 0
  · subst h0
    simp
    linarith
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have h := Real.log_le_sub_one_of_pos (div_pos hx₀ hx_pos)
    rw [Real.log_div hx₀.ne' hx_pos.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hx_pos.le
    have hdiv : x * (x₀ / x - 1) = x₀ - x := by
      field_simp [hx_pos.ne']
    rw [hdiv] at hmul
    linarith

private lemma neg_mul_log_concave_comb {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (-(a * Real.log a)) + t * (-(b * Real.log b)) ≤
      -(((1 - t) * a + t * b) * Real.log ((1 - t) * a + t * b)) := by
  set x₀ : ℝ := (1 - t) * a + t * b
  by_cases hx₀ : x₀ = 0
  · have ha1 : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) ha
    have hb1 : 0 ≤ t * b := mul_nonneg ht0 hb
    have h1 : (1 - t) * a = 0 := by dsimp only [x₀] at hx₀; linarith
    have h2 : t * b = 0 := by dsimp only [x₀] at hx₀; linarith
    have hta : (1 - t) * (-(a * Real.log a)) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h <;> simp [h]
    have htb : t * (-(b * Real.log b)) = 0 := by
      rcases mul_eq_zero.mp h2 with h | h <;> simp [h]
    rw [hx₀, hta, htb]
    simp
  · have hx₀_pos : 0 < x₀ := by
      have hnn : 0 ≤ x₀ := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ha) (mul_nonneg ht0 hb)
      exact lt_of_le_of_ne hnn (Ne.symm hx₀)
    have h1 := neg_mul_log_tangent ha hx₀_pos
    have h2 := neg_mul_log_tangent hb hx₀_pos
    have hcomb :=
      add_le_add
        (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left h2 ht0)
    have hsimp :
        (1 - t) * (-(x₀ * Real.log x₀) - (1 + Real.log x₀) * (a - x₀)) +
          t * (-(x₀ * Real.log x₀) - (1 + Real.log x₀) * (b - x₀)) =
          -(x₀ * Real.log x₀) := by
      dsimp only [x₀]
      ring
    linarith

/-- One-dimensional induction step for Harper's edge-isoperimetric inequality:
for `0 ≤ a ≤ b`,
`-((a + b) / 2) * log ((a + b) / 2) ≤ (-(a * log a) + -(b * log b)) / 2 + log 2 * (b - a) / 2`. -/
theorem harper_one_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    -(((a + b) / 2) * Real.log ((a + b) / 2)) ≤
      (-(a * Real.log a) + -(b * Real.log b)) / 2 + Real.log 2 * (b - a) / 2 := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hb_pos : 0 < b := lt_of_le_of_ne (by linarith) (Ne.symm hb0)
      rw [zero_add, Real.log_div hb_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [zero_mul, neg_zero, zero_add, sub_zero]
      linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hsum_pos : 0 < a + b := by linarith
    set p : ℝ := b / (a + b)
    set q : ℝ := a / (a + b)
    have hpq : p + q = 1 := by
      dsimp only [p, q]
      field_simp [hsum_pos.ne']
      ring
    have hq_pos : 0 < q := div_pos ha_pos hsum_pos
    have hq_le : q ≤ 1 / 2 := by
      dsimp only [q]
      rw [div_le_div_iff₀ hsum_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hq_term : q * Real.log 2 ≤ -(q * Real.log q) := by
      have hlog : Real.log q ≤ Real.log (1 / 2) := Real.log_le_log hq_pos hq_le
      rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at hlog
      nlinarith
    have hp_term : q * Real.log 2 ≤ -(p * Real.log p) := by
      set t : ℝ := 2 * q
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : t ≤ 1 := by dsimp only [t]; linarith
      have hp_eq : (1 - t) * 1 + t * (1 / 2 : ℝ) = p := by
        dsimp only [t]; linarith
      have hc := neg_mul_log_concave_comb (a := (1 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) ht0 ht1
      rw [hp_eq, Real.log_one, mul_zero, neg_zero, mul_zero, zero_add,
        Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at hc
      dsimp only [t] at hc
      linarith
    have hbin : 2 * q * Real.log 2 ≤ -(q * Real.log q) + -(p * Real.log p) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hbin (by linarith : 0 ≤ (a + b) / 2)
    have hlog_q : Real.log q = Real.log a - Real.log (a + b) :=
      Real.log_div ha_pos.ne' hsum_pos.ne'
    have hlog_p : Real.log p = Real.log b - Real.log (a + b) :=
      Real.log_div hb_pos.ne' hsum_pos.ne'
    have hlog_half : Real.log ((a + b) / 2) = Real.log (a + b) - Real.log 2 :=
      Real.log_div hsum_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)
    rw [hlog_q, hlog_p] at hmul
    rw [hlog_half]
    have h1 : (a + b) / 2 * (2 * q * Real.log 2) = a * Real.log 2 := by
      dsimp only [q]; field_simp [hsum_pos.ne']
    have h2 :
        (a + b) / 2 * (-(q * (Real.log a - Real.log (a + b))) +
          -(p * (Real.log b - Real.log (a + b)))) =
        (-(a * Real.log a) + -(b * Real.log b)) / 2 + (a + b) / 2 * Real.log (a + b) := by
      dsimp only [p, q]; field_simp [hsum_pos.ne']; ring
    rw [h1, h2] at hmul
    linarith

private lemma log_two_mul_exp_sub_one_le {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ Real.log 2) :
    Real.log 2 * (Real.exp s - 1) ≤ s := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := s / Real.log 2
  have ht0 : 0 ≤ t := div_nonneg hs0 hlog2.le
  have ht1 : t ≤ 1 := (div_le_one hlog2).mpr hs2
  have hc := log_concave_comb (a := (1 : ℝ)) (b := (2 : ℝ)) (by norm_num) (by norm_num) ht0 ht1
  have hlin : (1 - t) * 1 + t * 2 = 1 + t := by ring
  rw [hlin, Real.log_one, mul_zero, zero_add] at hc
  have hts : t * Real.log 2 = s := div_mul_cancel₀ s hlog2.ne'
  rw [hts] at hc
  have hexp : Real.exp s ≤ 1 + t := by
    calc Real.exp s ≤ Real.exp (Real.log (1 + t)) := Real.exp_le_exp.mpr hc
      _ = 1 + t := Real.exp_log (by linarith)
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp s - 1 ≤ t by linarith) hlog2.le
  have hmul_rhs : Real.log 2 * t = s := mul_div_cancel₀ s hlog2.ne'
  linarith

private lemma one_sub_exp_neg_le_ratio {s D : ℝ} (hs : 0 < s) (hsD : s ≤ D) :
    1 - Real.exp (-D) ≤ (D / s) * (1 - Real.exp (-s)) := by
  have hD : 0 < D := lt_of_lt_of_le hs hsD
  set t : ℝ := s / D
  have ht0 : 0 ≤ t := div_nonneg hs.le hD.le
  have ht1 : t ≤ 1 := (div_le_one hD).mpr hsD
  have hc := exp_convex_comb (u := (0 : ℝ)) (v := -D) ht0 ht1
  have harg : (1 - t) * 0 + t * (-D) = -s := by
    dsimp only [t]
    field_simp [hD.ne']
    ring
  rw [harg, Real.exp_zero, mul_one] at hc
  have hsub : t * (1 - Real.exp (-D)) ≤ 1 - Real.exp (-s) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (div_nonneg hD.le hs.le)
  have hcancel : (D / s) * (t * (1 - Real.exp (-D))) = 1 - Real.exp (-D) := by
    dsimp only [t]
    field_simp [hD.ne', hs.ne']
  linarith

private lemma linear_le_log_one_add {s x : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x)
    (hxs : x ≤ Real.exp s - 1) :
    (s / (Real.exp s - 1)) * x ≤ Real.log (1 + x) := by
  have hden : 0 < Real.exp s - 1 := by
    have : (1 : ℝ) < Real.exp s := Real.one_lt_exp_iff.mpr hs
    linarith
  set t : ℝ := x / (Real.exp s - 1)
  have ht0 : 0 ≤ t := div_nonneg hx0 hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr hxs
  have hc := log_concave_comb (a := (1 : ℝ)) (b := Real.exp s) (by norm_num) (Real.exp_pos s) ht0 ht1
  have hcomb : (1 - t) * 1 + t * Real.exp s = 1 + x := by
    have hmul : t * (Real.exp s - 1) = x := div_mul_cancel₀ x hden.ne'
    linarith
  rw [hcomb, Real.log_one, mul_zero, zero_add, Real.log_exp] at hc
  have hlhs : (s / (Real.exp s - 1)) * x = t * s := by
    dsimp only [t]; ring
  linarith

/-! ## Part 2. Cube splitting and Harper's inequality on `Fin n → Bool` -/

private lemma cubeDensity_nonneg' {n : ℕ} (P : (Fin n → Bool) → Prop) : 0 ≤ cubeDensity P := by
  unfold cubeDensity
  positivity

private lemma cubeDensity_le_one' {n : ℕ} (P : (Fin n → Bool) → Prop) : cubeDensity P ≤ 1 :=
  (cubeDensity_mono fun _ _ ↦ trivial).trans_eq (cubeDensity_true n)

private lemma cubeDensity_le_coalitionProb {n : ℕ} (P : (Fin n → Bool) → Prop) (T : Finset (Fin n)) :
    cubeDensity P ≤ coalitionProb P T :=
  cubeDensity_mono fun x hx ↦ ⟨x, hx, fun _ _ ↦ rfl⟩

private def consBool {n : ℕ} (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (α := fun _ ↦ Bool) b y

@[simp]
private lemma consBool_zero {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    consBool b y 0 = b := rfl

@[simp]
private lemma consBool_succ {n : ℕ} (b : Bool) (y : Fin n → Bool) (j : Fin n) :
    consBool b y j.succ = y j := rfl

private def headTailEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := consBool p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by
    rcases p with ⟨b, y⟩
    ext
    · rfl
    · simp [Fin.tail, consBool]
  right_inv x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      simp [Fin.tail, consBool]

private lemma card_filter_headTail {n : ℕ} (P : (Fin (n + 1) → Bool) → Prop) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun y : Fin n → Bool ↦ P (consBool false y))).card +
        (Finset.univ.filter (fun y : Fin n → Bool ↦ P (consBool true y))).card := by
  have hbi :
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ P (consBool p.1 p.2))).card := by
    refine Finset.card_bij (fun x _ ↦ (headTailEquiv n).symm x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have h := (headTailEquiv n).apply_symm_apply x
      simpa [headTailEquiv] using h.symm ▸ hx
    · intro x₁ _ x₂ _ h
      exact (headTailEquiv n).symm.injective h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨headTailEquiv n p, ?_, (headTailEquiv n).symm_apply_apply p⟩
      simp [headTailEquiv, hp]
  rw [hbi]
  have hpart :
      (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ P (consBool p.1 p.2))).card =
        (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦
          P (consBool p.1 p.2) ∧ p.1 = false)).card +
        (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦
          P (consBool p.1 p.2) ∧ p.1 = true)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨b, y⟩
      cases b <;> simp
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_filter] at hp1 hp2
      rw [hp1.2.2] at hp2
      exact Bool.false_ne_true hp2.2.2
  rw [hpart]
  congr 1
  · refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hP, hb⟩
      simpa [hb] using hP
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      exact ⟨(false, y), by simp [hy], rfl⟩
  · refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hP, hb⟩
      simpa [hb] using hP
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      exact ⟨(true, y), by simp [hy], rfl⟩

private lemma cubeDensity_headTail {n : ℕ} (P : (Fin (n + 1) → Bool) → Prop) :
    cubeDensity P =
      (cubeDensity (fun y : Fin n → Bool ↦ P (consBool false y)) +
        cubeDensity (fun y : Fin n → Bool ↦ P (consBool true y))) / 2 := by
  unfold cubeDensity
  rw [card_filter_headTail]
  push_cast
  rw [pow_succ]
  ring

private lemma consBool_mono_tail {n : ℕ} (b : Bool) {y₁ y₂ : Fin n → Bool} (h : y₁ ≤ y₂) :
    consBool b y₁ ≤ consBool b y₂ := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simpa using h j

private lemma consBool_false_le_true {n : ℕ} (y : Fin n → Bool) :
    consBool false y ≤ consBool true y := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

private lemma coalitionProb_zero_eq_head_true {n : ℕ} {P : (Fin (n + 1) → Bool) → Prop}
    (hmono : Monotone P) :
    coalitionProb P {0} = cubeDensity (fun y : Fin n → Bool ↦ P (consBool true y)) := by
  unfold coalitionProb
  rw [cubeDensity_headTail]
  have hslice : ∀ b : Bool,
      (fun y : Fin n → Bool ↦
        ∃ z, P z ∧ ∀ k ∉ ({0} : Finset (Fin (n + 1))), consBool b y k = z k) =
      (fun y : Fin n → Bool ↦ P (consBool true y)) := by
    intro b
    funext y
    apply propext
    constructor
    · rintro ⟨z, hPz, hzy⟩
      apply hmono _ hPz
      intro i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        have hj : j.succ ∉ ({0} : Finset (Fin (n + 1))) := by simp
        simp [(hzy j.succ hj).symm]
    · intro hP
      refine ⟨consBool true y, hP, fun k ↦ ?_⟩
      refine Fin.cases ?_ ?_ k
      · intro hk; exfalso; exact hk (by simp)
      · intro j _; simp
  rw [hslice false, hslice true]
  ring

private lemma coalitionProb_succ_eq_avg {n : ℕ} (P : (Fin (n + 1) → Bool) → Prop) (j : Fin n) :
    coalitionProb P {j.succ} =
      (coalitionProb (fun y : Fin n → Bool ↦ P (consBool false y)) {j} +
        coalitionProb (fun y : Fin n → Bool ↦ P (consBool true y)) {j}) / 2 := by
  unfold coalitionProb
  rw [cubeDensity_headTail]
  have hslice : ∀ b : Bool,
      (fun y : Fin n → Bool ↦
        ∃ z, P z ∧ ∀ k ∉ ({j.succ} : Finset (Fin (n + 1))), consBool b y k = z k) =
      (fun y : Fin n → Bool ↦
        ∃ w, P (consBool b w) ∧ ∀ k ∉ ({j} : Finset (Fin n)), y k = w k) := by
    intro b
    funext y
    apply propext
    constructor
    · rintro ⟨z, hPz, hzy⟩
      have hz0 : z 0 = b := by
        have h0 : (0 : Fin (n + 1)) ∉ ({j.succ} : Finset (Fin (n + 1))) := by
          simp [(Fin.succ_ne_zero j).symm]
        simpa using (hzy 0 h0).symm
      refine ⟨Fin.tail z, ?_, ?_⟩
      · have heq : consBool b (Fin.tail z) = z := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [hz0]
          · intro k; simp [Fin.tail]
        simpa [heq] using hPz
      · intro k hk
        have hk' : k.succ ∉ ({j.succ} : Finset (Fin (n + 1))) := by
          simpa using hk
        simpa [Fin.tail] using hzy k.succ hk'
    · rintro ⟨w, hPw, hwy⟩
      refine ⟨consBool b w, hPw, fun k ↦ ?_⟩
      refine Fin.cases ?_ ?_ k
      · intro _; simp
      · intro i hi
        have hi' : i ∉ ({j} : Finset (Fin n)) := by
          simpa using hi
        simpa using hwy i hi'
  rw [hslice false, hslice true]

/-- Harper's edge-isoperimetric inequality on `Fin n → Bool` for monotone
predicates, expressed via singleton coalition gains:
`-(μ * log μ) ≤ log 2 * ∑ i, (J_{i} - μ)`. -/
theorem harper_singleton_gain_sum : ∀ {n : ℕ} {P : (Fin n → Bool) → Prop},
    Monotone P →
      -(cubeDensity P * Real.log (cubeDensity P)) ≤
        Real.log 2 * ∑ i : Fin n, (coalitionProb P {i} - cubeDensity P)
  | 0, P, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      have hcard : (Finset.univ.filter P).card = 0 ∨ (Finset.univ.filter P).card = 1 := by
        have hle : (Finset.univ.filter P).card ≤ 1 := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin 0 → Bool)) P
          simpa using this
        omega
      rcases hcard with hc | hc
      · rw [cubeDensity, hc]; simp
      · rw [cubeDensity, hc]; simp
  | n + 1, P, hmono => by
      let P0 : (Fin n → Bool) → Prop := fun y ↦ P (consBool false y)
      let P1 : (Fin n → Bool) → Prop := fun y ↦ P (consBool true y)
      have hmono0 : Monotone P0 := fun _ _ hxy hP ↦ hmono (consBool_mono_tail false hxy) hP
      have hmono1 : Monotone P1 := fun _ _ hxy hP ↦ hmono (consBool_mono_tail true hxy) hP
      have ha_nn : 0 ≤ cubeDensity P0 := cubeDensity_nonneg' P0
      have hab : cubeDensity P0 ≤ cubeDensity P1 :=
        cubeDensity_mono (fun y hy ↦ hmono (consBool_false_le_true y) hy)
      have hdens : cubeDensity P = (cubeDensity P0 + cubeDensity P1) / 2 :=
        cubeDensity_headTail P
      have hsum_split :
          ∑ i : Fin (n + 1), (coalitionProb P {i} - cubeDensity P) =
            (cubeDensity P1 - cubeDensity P0) / 2 +
              (∑ j : Fin n, (coalitionProb P0 {j} - cubeDensity P0)) / 2 +
              (∑ j : Fin n, (coalitionProb P1 {j} - cubeDensity P1)) / 2 := by
        rw [Fin.sum_univ_succ, coalitionProb_zero_eq_head_true hmono]
        have htail :
            ∑ j : Fin n, (coalitionProb P {j.succ} - cubeDensity P) =
              (∑ j : Fin n, (coalitionProb P0 {j} - cubeDensity P0)) / 2 +
                (∑ j : Fin n, (coalitionProb P1 {j} - cubeDensity P1)) / 2 := by
          rw [← add_div, ← Finset.sum_add_distrib]
          simp_rw [div_eq_mul_inv]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [coalitionProb_succ_eq_avg P j, hdens]
          ring
        rw [htail, hdens]
        ring
      have ih0 := harper_singleton_gain_sum hmono0
      have ih1 := harper_singleton_gain_sum hmono1
      have h1d := harper_one_step ha_nn hab
      rw [hsum_split, hdens]
      linarith

/-! ## Part 3. Single-coordinate splitting and dual predicate -/

private lemma coalitionProb_singleton_eq {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (i : Fin n) :
    coalitionProb P {i} = cubeDensity (fun x ↦ P (Function.update x i true)) := by
  unfold coalitionProb
  congr 1
  funext x
  apply propext
  constructor
  · rintro ⟨y, hPy, hxy⟩
    apply hmono _ hPy
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · have hk' : k ∉ ({i} : Finset (Fin n)) := by simp [hk]
      simp [Function.update, hk, hxy k hk']
  · intro hx
    refine ⟨Function.update x i true, hx, fun k hk ↦ ?_⟩
    have hk' : k ≠ i := by simpa using hk
    simp [Function.update, hk']

private lemma card_slice_double {n : ℕ} (P : (Fin n → Bool) → Prop) (i : Fin n) (t : Bool) :
    (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t))).card =
      2 * (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = t)).card := by
  have hpart :
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t))).card =
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = t)).card +
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = !t)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, mem_union]
      cases t <;> cases hxi : x i <;> simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter] at hx1 hx2
      rw [hx1.2.2] at hx2
      cases t <;> simp at hx2
  have hflip :
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = !t)).card =
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = t)).card := by
    refine Finset.card_bij (fun x _ ↦ Function.update x i (!x i)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have hupd : Function.update (Function.update x i (!x i)) i t = Function.update x i t := by
        funext k; by_cases hk : k = i <;> simp [Function.update, hk]
      rw [hupd, Function.update_self, hx.2, Bool.not_not]
      exact ⟨hx.1, rfl⟩
    · intro x₁ _ x₂ _ h
      funext k
      by_cases hk : k = i
      · subst hk; have hi := congr_fun h k; simp at hi; exact hi
      · have hk' := congr_fun h k; simpa [Function.update, hk] using hk'
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨Function.update y i (!y i), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        have hupd : Function.update (Function.update y i (!y i)) i t = Function.update y i t := by
          funext k; by_cases hk : k = i <;> simp [Function.update, hk]
        rw [hupd, Function.update_self, hy.2]
        exact ⟨hy.1, rfl⟩
      · funext k; by_cases hk : k = i <;> simp [Function.update, hk]
  omega

private lemma card_split_coord {n : ℕ} (P : (Fin n → Bool) → Prop) (i : Fin n) :
    2 * (Finset.univ.filter P).card =
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i false))).card +
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card := by
  have hpartP :
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i false) ∧ x i = false)).card +
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true) ∧ x i = true)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, mem_union]
      cases hxi : x i
      · have heq : Function.update x i false = x := by
          funext k; by_cases hk : k = i <;> simp [Function.update, hk, hxi]
        simp [heq]
      · have heq : Function.update x i true = x := by
          funext k; by_cases hk : k = i <;> simp [Function.update, hk, hxi]
        simp [heq]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter] at hx1 hx2
      rw [hx1.2.2] at hx2
      exact Bool.false_ne_true hx2.2.2
  have hd0 := card_slice_double P i false
  have hd1 := card_slice_double P i true
  omega

private lemma coalitionProb_singleton_le_two_mul {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (i : Fin n) :
    coalitionProb P {i} ≤ 2 * cubeDensity P := by
  rw [coalitionProb_singleton_eq hmono i]
  unfold cubeDensity
  have hnat :
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card ≤
        2 * (Finset.univ.filter P).card := by
    have h := card_split_coord P i
    omega
  have hcast :
      ((Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card : ℝ) ≤
        2 * ((Finset.univ.filter P).card : ℝ) := by
    exact_mod_cast hnat
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hpow]
  have hr : 2 * ((Finset.univ.filter P).card / (2 : ℝ) ^ n) * (2 : ℝ) ^ n =
      2 * ((Finset.univ.filter P).card : ℝ) := by
    field_simp [hpow.ne']
  linarith

/-- Dual monotone predicate obtained by negating both inputs and output. -/
def dualPred {n : ℕ} (P : (Fin n → Bool) → Prop) : (Fin n → Bool) → Prop :=
  fun x ↦ ¬ P (fun k ↦ !x k)

private lemma dualPred_mono {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P) :
    Monotone (dualPred P) := by
  intro x y hxy hx hPy
  apply hx
  apply hmono _ hPy
  intro k
  have hk := hxy k
  cases hx' : x k <;> cases hy' : y k <;> simp_all

private lemma not_vec_invol {n : ℕ} (x : Fin n → Bool) :
    (fun k ↦ !(fun j ↦ !x j) k) = x := by
  funext k; simp

private lemma cubeDensity_dualPred {n : ℕ} (P : (Fin n → Bool) → Prop) :
    cubeDensity (dualPred P) = 1 - cubeDensity P := by
  unfold cubeDensity
  have hcard :
      (Finset.univ.filter (dualPred P)).card + (Finset.univ.filter P).card = 2 ^ n := by
    have hbij :
        (Finset.univ.filter (dualPred P)).card =
          (Finset.univ.filter (fun x : Fin n → Bool ↦ ¬ P x)).card := by
      refine Finset.card_bij (fun x _ ↦ (fun k ↦ !x k)) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, dualPred] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        funext k
        have hk := congr_fun h k
        cases h1 : x₁ k <;> cases h2 : x₂ k <;> simp_all
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        refine ⟨fun k ↦ !y k, ?_, not_vec_invol y⟩
        simp only [mem_filter, mem_univ, true_and, dualPred, not_vec_invol]
        exact hy
    rw [hbij]
    have hpart :
        (Finset.univ.filter (fun x : Fin n → Bool ↦ ¬ P x)).card + (Finset.univ.filter P).card =
          (Finset.univ : Finset (Fin n → Bool)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp [em']
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_filter] at hx1 hx2
        exact hx1.2 hx2.2
    have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
      simp [Fintype.card_pi]
    omega
  have hcast : ((Finset.univ.filter (dualPred P)).card : ℝ) +
      ((Finset.univ.filter P).card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hcard
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [hpow]
  linarith

private lemma singleton_gain_eq_half_pivotal {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (i : Fin n) :
    coalitionProb P {i} - cubeDensity P =
      cubeDensity (fun x ↦ P (Function.update x i true) ∧ ¬ P (Function.update x i false)) / 2 := by
  rw [coalitionProb_singleton_eq hmono i]
  unfold cubeDensity
  let Qpiv : (Fin n → Bool) → Prop :=
    fun x ↦ P (Function.update x i true) ∧ ¬ P (Function.update x i false)
  have hdiff :
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card =
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i false))).card +
        (Finset.univ.filter Qpiv).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, mem_union, Qpiv]
      constructor
      · intro ht
        by_cases hf : P (Function.update x i false)
        · exact Or.inl hf
        · exact Or.inr ⟨ht, hf⟩
      · rintro (hf | ⟨ht, _⟩)
        · apply hmono _ hf
          intro k; by_cases hk : k = i <;> simp [Function.update, hk]
        · exact ht
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter, Qpiv] at hx1 hx2
      exact hx2.2.2 hx1.2
  have hsplit := card_split_coord P i
  have hnat :
      2 * (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card =
        2 * (Finset.univ.filter P).card + (Finset.univ.filter Qpiv).card := by
    omega
  have hcast :
      (2 : ℝ) * ((Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card : ℝ) =
        (2 : ℝ) * ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter Qpiv).card : ℝ) := by
    exact_mod_cast hnat
  have hQpiv :
      (@Finset.filter (Fin n → Bool)
        (fun x ↦ P (Function.update x i true) ∧ ¬ P (Function.update x i false))
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card =
      (Finset.univ.filter Qpiv).card := by
    congr 1; ext x; simp [Qpiv]
  rw [hQpiv]
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [hpow]
  linarith

private lemma singleton_gain_dualPred {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (i : Fin n) :
    coalitionProb (dualPred P) {i} - cubeDensity (dualPred P) =
      coalitionProb P {i} - cubeDensity P := by
  rw [singleton_gain_eq_half_pivotal (dualPred_mono hmono) i, singleton_gain_eq_half_pivotal hmono i]
  congr 1
  unfold cubeDensity
  congr 1
  norm_cast
  refine Finset.card_bij (fun x _ ↦ (fun k ↦ !x k)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with ⟨ht, hf⟩
    dsimp only [dualPred] at ht hf
    have h1 : (fun k ↦ !(Function.update x i true) k) = Function.update (fun k ↦ !x k) i false := by
      funext k; by_cases hk : k = i <;> simp [Function.update, hk]
    have h2 : (fun k ↦ !(Function.update x i false) k) = Function.update (fun k ↦ !x k) i true := by
      funext k; by_cases hk : k = i <;> simp [Function.update, hk]
    rw [h1] at ht
    rw [h2] at hf
    exact ⟨not_not.mp hf, ht⟩
  · intro x₁ _ x₂ _ h
    funext k
    have hk := congr_fun h k
    cases h1 : x₁ k <;> cases h2 : x₂ k <;> simp_all
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    refine ⟨fun k ↦ !y k, ?_, not_vec_invol y⟩
    simp only [mem_filter, mem_univ, true_and]
    dsimp only [dualPred]
    have h1 : (fun k ↦ !(Function.update (fun j ↦ !y j) i true) k) = Function.update y i false := by
      funext k; by_cases hk : k = i <;> simp [Function.update, hk]
    have h2 : (fun k ↦ !(Function.update (fun j ↦ !y j) i false) k) = Function.update y i true := by
      funext k; by_cases hk : k = i <;> simp [Function.update, hk]
    rw [h1, h2]
    exact ⟨hy.2, not_not.mpr hy.1⟩

/-- Harper's edge-isoperimetric inequality applied to the complement of `P`:
`-((1 - μ) * log (1 - μ)) ≤ log 2 * ∑ i, (J_{i} - μ)`. -/
theorem harper_complement_singleton_gain_sum {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) :
    -((1 - cubeDensity P) * Real.log (1 - cubeDensity P)) ≤
      Real.log 2 * ∑ i : Fin n, (coalitionProb P {i} - cubeDensity P) := by
  have h := harper_singleton_gain_sum (dualPred_mono hmono)
  have hsum :
      ∑ i : Fin n, (coalitionProb (dualPred P) {i} - cubeDensity (dualPred P)) =
        ∑ i : Fin n, (coalitionProb P {i} - cubeDensity P) :=
    Finset.sum_congr rfl fun i _ ↦ singleton_gain_dualPred hmono i
  rw [hsum, cubeDensity_dualPred] at h
  exact h

/-! ## Part 4. Concavity chain, Double-Harper universal bound, and sharp corners -/

/-- Concavity chain connecting the linear total influence to the singleton log-gain sum:
`(s / (exp s - 1)) * ∑ i, (J_{i} - μ) / μ ≤ ∑ i, log (J_{i} / μ)`
whenever `0 < s` and every singleton satisfies `J_{i} ≤ μ * exp s`. -/
theorem singleton_gain_sum_le_log_sum {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hμ : 0 < cubeDensity P) {s : ℝ} (hs : 0 < s)
    (hsingle : ∀ i : Fin n, coalitionProb P {i} ≤ cubeDensity P * Real.exp s) :
    (s / (Real.exp s - 1)) *
        ∑ i : Fin n, ((coalitionProb P {i} - cubeDensity P) / cubeDensity P) ≤
      ∑ i : Fin n, Real.log (coalitionProb P {i} / cubeDensity P) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set δ : ℝ := (coalitionProb P {i} - cubeDensity P) / cubeDensity P
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr (cubeDensity_le_coalitionProb P {i})) hμ.le
  have hδs : δ ≤ Real.exp s - 1 := by
    dsimp only [δ]
    rw [div_le_iff₀ hμ]
    linarith [hsingle i]
  have h1δ : 1 + δ = coalitionProb P {i} / cubeDensity P := by
    dsimp only [δ]
    field_simp [hμ.ne']
    ring
  rw [← h1δ]
  exact linear_le_log_one_add hs hδ0 hδs

/-- Unrestricted double-Harper bound in terms of total singleton influence:
for any monotone `P` with `0 < μ` and `0 < s ≤ D = log (1 / μ)`,
`D * (-log (1 - exp (-s))) ≤ (1 + log (D / s)) * log 2 * ∑ i, (J_{i} - μ) / μ`. -/
theorem double_harper_influence_bound {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (hμ : 0 < cubeDensity P)
    {s : ℝ} (hs : 0 < s) (hsD : s ≤ Real.log (1 / cubeDensity P)) :
    Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-s))) ≤
      (1 + Real.log (Real.log (1 / cubeDensity P) / s)) *
        Real.log 2 * ∑ i : Fin n, ((coalitionProb P {i} - cubeDensity P) / cubeDensity P) := by
  set μ : ℝ := cubeDensity P
  set D : ℝ := Real.log (1 / μ)
  have hD_pos : 0 < D := lt_of_lt_of_le hs hsD
  have hμ_lt_one : μ < 1 := by
    by_contra hge
    push Not at hge
    have hle1 : 1 / μ ≤ 1 := (div_le_one hμ).mpr hge
    have hD_le0 : D ≤ 0 := by
      dsimp only [D]
      have := Real.log_le_log (by positivity) hle1
      simpa using this
    linarith
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt_one
  have hexp_neg_D : Real.exp (-D) = μ := by
    dsimp only [D]
    rw [Real.log_div one_ne_zero hμ.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hμ]
  have h1es_pos : 0 < 1 - Real.exp (-s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hw_ub : -Real.log (1 - Real.exp (-s)) ≤ -Real.log (1 - μ) + Real.log (D / s) := by
    have hratio := one_sub_exp_neg_le_ratio hs hsD
    rw [hexp_neg_D] at hratio
    have hlog := Real.log_le_log h1μ_pos hratio
    rw [Real.log_mul (div_pos hD_pos hs).ne' h1es_pos.ne'] at hlog
    linarith
  set S : ℝ := ∑ i : Fin n, ((coalitionProb P {i} - μ) / μ)
  have hS_eq : S * μ = ∑ i : Fin n, (coalitionProb P {i} - μ) := by
    dsimp only [S]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_assoc, inv_mul_cancel₀ hμ.ne', mul_one]
  have hharper_F : D ≤ Real.log 2 * S := by
    have h := harper_singleton_gain_sum hmono
    change -(μ * Real.log μ) ≤ Real.log 2 * ∑ i : Fin n, (coalitionProb P {i} - μ) at h
    rw [← hS_eq] at h
    have hD_eq : μ * D = -(μ * Real.log μ) := by
      dsimp only [D]
      rw [Real.log_div one_ne_zero hμ.ne', Real.log_one, zero_sub]
      ring
    nlinarith
  have hharper_comp : D * (-Real.log (1 - μ)) ≤ Real.log 2 * S := by
    have h := harper_complement_singleton_gain_sum hmono
    change -((1 - μ) * Real.log (1 - μ)) ≤ Real.log 2 * ∑ i : Fin n, (coalitionProb P {i} - μ) at h
    rw [← hS_eq] at h
    have hdiv : ((1 - μ) / μ) * (-Real.log (1 - μ)) ≤ Real.log 2 * S := by
      have h' : (1 - μ) * (-Real.log (1 - μ)) ≤ (Real.log 2 * S) * μ := by linarith
      have hdiv' := div_le_div_of_nonneg_right h' hμ.le
      have hr : (Real.log 2 * S) * μ / μ = Real.log 2 * S := mul_div_cancel_right₀ _ hμ.ne'
      have hl : (1 - μ) * (-Real.log (1 - μ)) / μ = ((1 - μ) / μ) * (-Real.log (1 - μ)) := by ring
      linarith
    have hD_le_odds : D ≤ (1 - μ) / μ := by
      have h1 := Real.add_one_le_exp D
      have hexpD : Real.exp D = 1 / μ := Real.exp_log (by positivity)
      rw [hexpD] at h1
      have hsub : 1 / μ - 1 = (1 - μ) / μ := by field_simp [hμ.ne']
      linarith
    have hlog_nn : 0 ≤ -Real.log (1 - μ) := by
      have : Real.log (1 - μ) ≤ 0 := Real.log_nonpos h1μ_pos.le (by linarith [cubeDensity_nonneg' P])
      linarith
    calc D * (-Real.log (1 - μ))
        ≤ ((1 - μ) / μ) * (-Real.log (1 - μ)) := mul_le_mul_of_nonneg_right hD_le_odds hlog_nn
      _ ≤ Real.log 2 * S := hdiv
  have hlogDs_nn : 0 ≤ Real.log (D / s) :=
    Real.log_nonneg ((one_le_div hs).mpr hsD)
  have hstep1 : D * (-Real.log (1 - Real.exp (-s))) ≤
      D * (-Real.log (1 - μ)) + D * Real.log (D / s) := by
    nlinarith [mul_le_mul_of_nonneg_left hw_ub hD_pos.le]
  have hstep2 : D * Real.log (D / s) ≤ Real.log (D / s) * (Real.log 2 * S) := by
    have := mul_le_mul_of_nonneg_right hharper_F hlogDs_nn
    linarith
  linarith

/-- Universal logarithmic double-Harper rate bound:
for any monotone `P` on `Fin n → Bool` with `0 < μ`, `0 < s ≤ log 2`,
`s ≤ D = log (1 / μ)`, and every singleton satisfying `J_{i} ≤ μ * exp s`,
`D * (-log (1 - exp (-s))) ≤ (1 + log (D / s)) * n * s`. -/
theorem double_harper_rate_bound {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (hμ : 0 < cubeDensity P)
    {s : ℝ} (hs : 0 < s) (hs2 : s ≤ Real.log 2)
    (hsD : s ≤ Real.log (1 / cubeDensity P))
    (hsingle : ∀ i : Fin n, coalitionProb P {i} ≤ cubeDensity P * Real.exp s) :
    Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-s))) ≤
      (1 + Real.log (Real.log (1 / cubeDensity P) / s)) * (n : ℝ) * s := by
  have hinf := double_harper_influence_bound hmono hμ hs hsD
  have hsum_le :
      ∑ i : Fin n, ((coalitionProb P {i} - cubeDensity P) / cubeDensity P) ≤
        (n : ℝ) * (Real.exp s - 1) := by
    calc ∑ i : Fin n, ((coalitionProb P {i} - cubeDensity P) / cubeDensity P)
        ≤ ∑ _i : Fin n, (Real.exp s - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [div_le_iff₀ hμ]
          linarith [hsingle i]
      _ = (n : ℝ) * (Real.exp s - 1) := by simp; ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogDs_nn : 0 ≤ Real.log (Real.log (1 / cubeDensity P) / s) :=
    Real.log_nonneg ((one_le_div hs).mpr hsD)
  have hfac_nn : 0 ≤ 1 + Real.log (Real.log (1 / cubeDensity P) / s) := by linarith
  have hexp_bound := log_two_mul_exp_sub_one_le hs.le hs2
  have hprod :
      Real.log 2 * ∑ i : Fin n, ((coalitionProb P {i} - cubeDensity P) / cubeDensity P) ≤
        (n : ℝ) * s := by
    calc Real.log 2 * ∑ i : Fin n, ((coalitionProb P {i} - cubeDensity P) / cubeDensity P)
        ≤ Real.log 2 * ((n : ℝ) * (Real.exp s - 1)) := mul_le_mul_of_nonneg_left hsum_le hlog2.le
      _ = (n : ℝ) * (Real.log 2 * (Real.exp s - 1)) := by ring
      _ ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_left hexp_bound (Nat.cast_nonneg n)
  calc Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-s)))
      ≤ (1 + Real.log (Real.log (1 / cubeDensity P) / s)) *
          (Real.log 2 * ∑ i : Fin n, ((coalitionProb P {i} - cubeDensity P) / cubeDensity P)) := by
        linarith
    _ ≤ (1 + Real.log (Real.log (1 / cubeDensity P) / s)) * ((n : ℝ) * s) :=
        mul_le_mul_of_nonneg_left hprod hfac_nn
    _ = (1 + Real.log (Real.log (1 / cubeDensity P) / s)) * (n : ℝ) * s := by ring

/-- Exact sharp corner `s = D = log (1 / μ)` (e.g. when a single voter forces a win),
in its sharpened singleton-log-gain form:
`D * (-log (1 - exp (-D))) ≤ log 2 * ∑ i, log (J_{i} / μ)`. -/
theorem sharp_corner_rate_eq_D_log_sum {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (hμ : 0 < cubeDensity P) (hμ1 : cubeDensity P < 1) :
    Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-Real.log (1 / cubeDensity P)))) ≤
      Real.log 2 * ∑ i : Fin n, Real.log (coalitionProb P {i} / cubeDensity P) := by
  set μ : ℝ := cubeDensity P
  set D : ℝ := Real.log (1 / μ)
  have hD_pos : 0 < D := Real.log_pos ((one_lt_div hμ).mpr hμ1)
  have hexpD : Real.exp D = 1 / μ := Real.exp_log (by positivity)
  have hexp_neg_D : Real.exp (-D) = μ := by
    rw [Real.exp_neg, hexpD, one_div, inv_inv]
  have hodds : Real.exp D - 1 = (1 - μ) / μ := by
    rw [hexpD]; field_simp [hμ.ne']
  have hodds_pos : 0 < Real.exp D - 1 := by
    have : (1 : ℝ) < Real.exp D := Real.one_lt_exp_iff.mpr hD_pos
    linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set S : ℝ := ∑ i : Fin n, ((coalitionProb P {i} - μ) / μ)
  have hS_eq : S * μ = ∑ i : Fin n, (coalitionProb P {i} - μ) := by
    dsimp only [S]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_assoc, inv_mul_cancel₀ hμ.ne', mul_one]
  have hcomp : (Real.exp D - 1) * (-Real.log (1 - μ)) ≤ Real.log 2 * S := by
    have h := harper_complement_singleton_gain_sum hmono
    change -((1 - μ) * Real.log (1 - μ)) ≤ Real.log 2 * ∑ i : Fin n, (coalitionProb P {i} - μ) at h
    rw [← hS_eq] at h
    have h' : (1 - μ) * (-Real.log (1 - μ)) ≤ (Real.log 2 * S) * μ := by linarith
    have hdiv := div_le_div_of_nonneg_right h' hμ.le
    have hr : (Real.log 2 * S) * μ / μ = Real.log 2 * S := mul_div_cancel_right₀ _ hμ.ne'
    have hl : (1 - μ) * (-Real.log (1 - μ)) / μ = (Real.exp D - 1) * (-Real.log (1 - μ)) := by
      rw [hodds]; ring
    linarith
  have hscaled : D * (-Real.log (1 - μ)) ≤ Real.log 2 * ((D / (Real.exp D - 1)) * S) := by
    have hm := mul_le_mul_of_nonneg_left hcomp (div_nonneg hD_pos.le hodds_pos.le)
    have hl : (D / (Real.exp D - 1)) * ((Real.exp D - 1) * (-Real.log (1 - μ))) =
        D * (-Real.log (1 - μ)) := by
      field_simp [hodds_pos.ne']
    have hr : (D / (Real.exp D - 1)) * (Real.log 2 * S) =
        Real.log 2 * ((D / (Real.exp D - 1)) * S) := by ring
    linarith
  have hsingle : ∀ i : Fin n, coalitionProb P {i} ≤ μ * Real.exp D := by
    intro i
    rw [hexpD, mul_one_div_cancel hμ.ne']
    exact cubeDensity_le_one' _
  have hconc := singleton_gain_sum_le_log_sum hμ hD_pos hsingle
  rw [hexp_neg_D]
  exact hscaled.trans (mul_le_mul_of_nonneg_left hconc hlog2.le)

/-- Exact sharp corner `s = D = log (1 / μ)` of inequality (1):
`D * (-log (1 - exp (-D))) ≤ n * D * log 2`. -/
theorem sharp_corner_rate_eq_D {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (hμ : 0 < cubeDensity P) (hμ1 : cubeDensity P < 1) :
    Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-Real.log (1 / cubeDensity P)))) ≤
      (n : ℝ) * Real.log (1 / cubeDensity P) * Real.log 2 := by
  have h1 := sharp_corner_rate_eq_D_log_sum hmono hμ hμ1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsum :
      ∑ i : Fin n, Real.log (coalitionProb P {i} / cubeDensity P) ≤
        (n : ℝ) * Real.log (1 / cubeDensity P) := by
    calc ∑ i : Fin n, Real.log (coalitionProb P {i} / cubeDensity P)
        ≤ ∑ _i : Fin n, Real.log (1 / cubeDensity P) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hci_pos : 0 < coalitionProb P {i} :=
            lt_of_lt_of_le hμ (cubeDensity_le_coalitionProb P {i})
          exact Real.log_le_log (div_pos hci_pos hμ)
            (div_le_div_of_nonneg_right (cubeDensity_le_one' _) hμ.le)
      _ = (n : ℝ) * Real.log (1 / cubeDensity P) := by simp
  calc Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-Real.log (1 / cubeDensity P))))
      ≤ Real.log 2 * ∑ i : Fin n, Real.log (coalitionProb P {i} / cubeDensity P) := h1
    _ ≤ Real.log 2 * ((n : ℝ) * Real.log (1 / cubeDensity P)) :=
        mul_le_mul_of_nonneg_left hsum hlog2.le
    _ = (n : ℝ) * Real.log (1 / cubeDensity P) * Real.log 2 := by ring

/-- Exact sharp corner `s = log 2` in singleton-log-gain form:
`D * (-log (1 - exp (-log 2))) ≤ log 2 * ∑ i, log (J_{i} / μ)`. -/
theorem sharp_corner_rate_eq_log_two_log_sum {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (hμ : 0 < cubeDensity P) :
    Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-Real.log 2))) ≤
      Real.log 2 * ∑ i : Fin n, Real.log (coalitionProb P {i} / cubeDensity P) := by
  set μ : ℝ := cubeDensity P
  set D : ℝ := Real.log (1 / μ)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : -Real.log (1 - Real.exp (-Real.log 2)) = Real.log 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hsub : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [hsub, Real.log_inv, neg_neg]
  set S : ℝ := ∑ i : Fin n, ((coalitionProb P {i} - μ) / μ)
  have hS_eq : S * μ = ∑ i : Fin n, (coalitionProb P {i} - μ) := by
    dsimp only [S]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_assoc, inv_mul_cancel₀ hμ.ne', mul_one]
  have hharper : D ≤ Real.log 2 * S := by
    have h := harper_singleton_gain_sum hmono
    change -(μ * Real.log μ) ≤ Real.log 2 * ∑ i : Fin n, (coalitionProb P {i} - μ) at h
    rw [← hS_eq] at h
    have hD_eq : μ * D = -(μ * Real.log μ) := by
      dsimp only [D]
      rw [Real.log_div one_ne_zero hμ.ne', Real.log_one, zero_sub]
      ring
    nlinarith
  have hsingle : ∀ i : Fin n, coalitionProb P {i} ≤ μ * Real.exp (Real.log 2) := by
    intro i
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact coalitionProb_singleton_le_two_mul hmono i
  have hconc := singleton_gain_sum_le_log_sum hμ hlog2 hsingle
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconc
  have hconc' : Real.log 2 * S ≤ ∑ i : Fin n, Real.log (coalitionProb P {i} / μ) := by
    have hdiv1 : Real.log 2 / ((2 : ℝ) - 1) = Real.log 2 := by norm_num
    rw [hdiv1] at hconc
    exact hconc
  rw [hhalf]
  have hstep : D * Real.log 2 ≤ Real.log 2 * (Real.log 2 * S) := by
    have := mul_le_mul_of_nonneg_left hharper hlog2.le
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_left hconc' hlog2.le)

/-- Exact sharp corner `s = log 2` of inequality (1):
`D * (-log (1 - exp (-log 2))) ≤ n * (log 2) * log 2`. -/
theorem sharp_corner_rate_eq_log_two {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (hμ : 0 < cubeDensity P) :
    Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-Real.log 2))) ≤
      (n : ℝ) * Real.log 2 * Real.log 2 := by
  have h1 := sharp_corner_rate_eq_log_two_log_sum hmono hμ
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsum :
      ∑ i : Fin n, Real.log (coalitionProb P {i} / cubeDensity P) ≤ (n : ℝ) * Real.log 2 := by
    calc ∑ i : Fin n, Real.log (coalitionProb P {i} / cubeDensity P)
        ≤ ∑ _i : Fin n, Real.log 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hci_pos : 0 < coalitionProb P {i} :=
            lt_of_lt_of_le hμ (cubeDensity_le_coalitionProb P {i})
          have hle2 : coalitionProb P {i} / cubeDensity P ≤ 2 := by
            rw [div_le_iff₀ hμ]
            exact coalitionProb_singleton_le_two_mul hmono i
          exact Real.log_le_log (div_pos hci_pos hμ) hle2
      _ = (n : ℝ) * Real.log 2 := by simp
  calc Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-Real.log 2)))
      ≤ Real.log 2 * ∑ i : Fin n, Real.log (coalitionProb P {i} / cubeDensity P) := h1
    _ ≤ Real.log 2 * ((n : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left hsum hlog2.le
    _ = (n : ℝ) * Real.log 2 * Real.log 2 := by ring

end
end P358
