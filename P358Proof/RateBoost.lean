module

public import P358Proof.RateRusso
public import P358Proof.RateStability

@[expose] public section


/-! A one-point biased growth criterion. All biases in massAt are NO probabilities.
The event of winning after a random coalition is exactly the change of
measure toward yes. -/
noncomputable section
namespace P358.Rate
open Real Set Finset Filter
open P358.Reduction OMA.S_bourgain_p358

variable {n : ℕ} {P : V n → Prop} {s θ C : ℝ}

def randomGain (P : V n → Prop) (u : V n) :=
  prob (fun x ↦ P (forceOn (support u) x))

lemma randomGain_cons (P : V (n+1) → Prop) (t : Bool) (u : V n) :
    randomGain P (Fin.cons t u) =
      (randomGain (fun x ↦ P (Fin.cons t x)) u +
       randomGain (fun x ↦ P (Fin.cons true x)) u)/2 := by
  have he (v : Bool) (x : V n) :
      forceOn (support (Fin.cons t u)) (Fin.cons v x) =
        Fin.cons (t || v) (forceOn (support u) x) := by
    funext j
    cases j using Fin.cases <;> cases t <;> simp [forceOn]
  unfold randomGain prob
  rw [fair_succ]
  simp only [he,Bool.or_false,Bool.or_true]

theorem random_bias (P : V n → Prop) (θ : ℝ) :
    massAt P ((1-θ)/2) = av (flat n θ) (randomGain P) := by
  induction n with
  | zero =>
    rw [massAt, av_zero, av_zero, randomGain,prob,fair,av_zero]
    exact congrArg (fun x ↦ ind (P x)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [mass_succ, ih, ih, av_succ, show flat (n+1) θ ∘ Fin.succ = flat n θ from rfl]
    simp only [randomGain_cons,show flat (n+1) θ 0 = θ from rfl,
      show ∀ a b : ℝ, (a+b)/2=(1/2:ℝ)*(a+b) by intros;ring, av_mul,av_add]
    ring

lemma binomial_mgf (n : ℕ) (s θ : ℝ) :
    av (flat n θ) (fun u ↦ exp (s * (support u).card)) = (1 + θ*(exp s-1))^n := by
  induction n with
  | zero => simp [av_zero,support]
  | succ n ih =>
    have he (v : Bool) (x : V n) : ((support (Fin.cons v x)).card:ℝ) =
        (if v then 1 else 0) + (support x).card := by
      simp only [support,card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      push_cast
      split <;> rfl
    rw [av_succ,show flat (n+1) θ ∘ Fin.succ = flat n θ from rfl]
    simp only [he,show flat (n+1) θ 0 = θ from rfl,Bool.false_eq_true,↓reduceIte,
      zero_add,mul_add,mul_one,exp_add,av_mul,ih]
    rw [pow_succ]
    ring

theorem biased_cap (hm : Monotone P) (hc : Controlled P s) (hθ : θ ∈ Icc (0:ℝ) 1) :
    massAt P ((1-θ)/2) ≤ prob P * (1 + θ*(exp s-1))^n := by
  rw [random_bias,← binomial_mgf,← av_mul]
  apply av_mono (valid_flat hθ)
  intro u
  have h : (fun x ↦ P (forceOn (support u) x)) = Winner P (support u) := by
    funext x
    exact propext (force_wins hm _ _)
  rw [randomGain,h]
  exact hc _

lemma biased_cap_exp (hm : Monotone P) (hc : Controlled P s) (hs : 0 ≤ s)
    (hθ : θ ∈ Icc (0:ℝ) 1) :
    massAt P ((1-θ)/2) ≤ prob P * exp (n * (θ * (exp s - 1))) := by
  have hx := mul_nonneg hθ.1 (sub_nonneg.mpr (one_le_exp_iff.mpr hs))
  apply (biased_cap hm hc hθ).trans
  rw [exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (prob_nn P)
  apply pow_le_pow_left₀ (by linarith)
  rw [add_comm]
  exact add_one_le_exp _

/-- It would suffice to find one bias, allowed to depend on the rule,
at which the logarithm of the reciprocal density is halved. -/
def OneBias (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : V n → Prop), Monotone P → 0 < prob P → prob P < 1 →
    ∀ s : ℝ, 0 < s → Controlled P s →
      ∃ θ ∈ Icc (0:ℝ) 1, θ * width s ≤ C ∧
        Real.sqrt (prob P) ≤ massAt P ((1-θ)/2)

lemma bounded_cost (hs : 0 < s) (hC : 1 ≤ C) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hb : θ * width s ≤ C) :
    θ * (exp s - 1) * (-log (1 - exp (-s))) ≤ 2 * C * s := by
  have ha : 0 < 1 - exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hl : 0 < -log (1-exp (-s)) :=
    neg_pos.mpr (log_neg ha (by linarith [exp_pos (-s)]))
  have hc : 0 < C := by linarith
  by_cases h : s ≤ 1/2
  · have hh := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp
      (show θ * (-log (1-exp (-s))) / log 2 ≤ C by rw [mul_div_assoc]; exact hb)
    have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hb' : θ * (-log (1-exp (-s))) ≤ C := by
      linarith only [hh,mul_le_mul_of_nonneg_left hlog hc.le]
    have he := mul_le_mul_of_nonneg_left (Reduction.exp_linear hs.le h)
      (mul_nonneg hθ.1 hl.le)
    linarith only [he,mul_le_mul_of_nonneg_right hb' hs.le]
  · have hm : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
    have hx := log_le_sub_one_of_pos (inv_pos.mpr ha)
    rw [log_inv] at hx
    have hu : (exp s - 1) * (1 - exp (-s))⁻¹ = exp s := by
      rw [← div_eq_mul_inv,div_eq_iff ha.ne']
      rw [mul_sub,mul_one,← exp_add,add_neg_cancel,exp_zero]
    have hh := mul_le_mul_of_nonneg_left hx hm.le
    rw [mul_sub,hu,mul_one] at hh
    apply le_trans (b := (1:ℝ))
    · linarith only [mul_le_mul_of_nonneg_left hh hθ.1,hθ.2]
    · linarith only [mul_le_mul_of_nonneg_right hC hs.le,h]

theorem one_bias_rate (hC : 1 ≤ C) (h : OneBias C) : RateBound (4 * C / log 2) := by
  intro n Q hm hp hu r hr hc
  obtain ⟨t,ht,hb,hq⟩ := h n Q hm hp hu r hr hc
  have he := hq.trans (biased_cap_exp hm hc hr.le ht)
  have hl := log_le_log (Real.sqrt_pos.mpr hp) he
  rw [Real.log_sqrt hp.le,log_mul hp.ne' (exp_pos _).ne',log_exp] at hl
  have hh : log (1/prob Q) ≤ 2 * ((n:ℝ) * (t * (exp r - 1))) := by
    rw [one_div,log_inv]
    linarith
  have ha : 0 < 1 - exp (-r) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hw : 0 < -log (1-exp (-r)) :=
    neg_pos.mpr (log_neg ha (by linarith [exp_pos (-r)]))
  rw [show 4*C / log 2 * n * r * log 2 = 4*C * n * r by
    have := log_pos (by norm_num : (1:ℝ)<2)
    field_simp]
  linarith only [mul_le_mul_of_nonneg_right hh hw.le,
    mul_le_mul_of_nonneg_left (bounded_cost hr hC ht hb) (Nat.cast_nonneg (α := ℝ) n)]

/-- This conclusion still has an explicit, unproved premise. -/
theorem one_bias_excludes (hC : 1 ≤ C) (h : OneBias C) :
    ¬ LowDensityNoInfluentialCoalition :=
  excludes_p358 (div_pos (mul_pos (by norm_num) (by linarith : 0 < C))
    (log_pos (by norm_num : (1:ℝ)<2))) (one_bias_rate hC h)

/-- In particular, even a mere unbounded multiplicative growth theorem at
theta = O(1/log n) for this class would rule out a P358 family. -/
theorem slow_growth (h : LowDensityNoInfluentialCoalition) :
    ∃ β : ℝ, 0 < β ∧ ∃ Q : ∀ n : ℕ, V n → Prop, (∀ n, Monotone (Q n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) < prob (Q n) ∧
        Controlled (Q n) (slope (2*β) n) ∧
        ∀ t ∈ Icc (0:ℝ) 1, massAt (Q n) ((1-t)/2) ≤
          prob (Q n) * exp (40*β*t*log n)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Fin n),
        T.card ≤ n / 20 → prob (Winner (Q n) T) ≤ ε := by
  obtain ⟨β,hβ,Q,hm,hq,hsmall,_⟩ := stable_family h
  refine ⟨β,hβ,Q,hm,?_,hsmall⟩
  have hh : 0 < 1 / (40*β) := by positivity
  filter_upwards [hq,eventually_gt_atTop 0,eventually_log.eventually (eventually_gt_atTop 0),
    (log_power_small 1 (by norm_num : (0:ℝ)<1)).eventually (gt_mem_nhds hh)]
      with n hden hn hl he
  refine ⟨hden.1,hden.2,?_⟩
  intro t ht
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : 0 ≤ slope (2*β) n := by unfold Reduction.slope; positivity
  have hlim : slope (2*β) n ≤ 1/2 := by
    rw [rpow_one,rpow_one] at he
    have := (div_lt_div_iff₀ hn' (by positivity)).mp he
    unfold Reduction.slope
    apply (div_le_iff₀ hn').mpr
    linarith
  apply (biased_cap_exp (hm n) hden.2 hs ht).trans
  apply mul_le_mul_of_nonneg_left _ (prob_nn _)
  apply exp_le_exp.mpr
  have hcalc : (n:ℝ) * (t * (2 * slope (2*β) n)) = 40*β*t*log n := by
    unfold Reduction.slope
    field_simp
    ring
  rw [← hcalc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_linear hs hlim) ht.1) hn'.le

end P358.Rate
end
