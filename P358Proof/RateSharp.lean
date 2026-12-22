module

public import P358Proof.RateHarper
public import P358Proof.RateRusso

@[expose] public section


/-! Interpolating the two edge bounds, retaining the exact constant
at both ends of the interval of possible coalition rates. -/
noncomputable section
namespace P358.Rate
open Real Set Finset

/-- Conversion from relative singleton gain to log rate. -/
def discount (s : ℝ) : ℝ := s / (exp s - 1)

lemma discount_pos {s : ℝ} (hs : 0 < s) : 0 < discount s :=
  div_pos hs (sub_pos.mpr (one_lt_exp_iff.mpr hs))

lemma discount_decreases {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    discount t ≤ discount s := by
  have ht := hs.trans_le hst
  unfold discount
  rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr ht))
    (sub_pos.mpr (one_lt_exp_iff.mpr hs))]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-s)) (exp_pos s).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  have h' := mul_le_mul_of_nonneg_right (add_one_le_exp (t-s)) (exp_pos s).le
  rw [← exp_add,sub_add_cancel] at h'
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hst),
    mul_le_mul_of_nonneg_left h' hs.le]

/-- Integrate the exact slope in the logarithmic scale, freezing it at s. -/
theorem width_increment {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    -log (1 - exp (-s)) ≤ -log (1 - exp (-t)) + discount s * log (t/s) := by
  let f : ℝ → ℝ := fun x ↦ discount s * log x - log (1 - exp (-x))
  have hd (x : ℝ) (hx : x ∈ Icc s t) :
      HasDerivAt f (discount s / x - 1/(exp x - 1)) x := by
    have hx0 : 0 < x := hs.trans_le hx.1
    have hxe : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0))
    have hxe' : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx0)
    have h1 := ((hasDerivAt_id' x).log hx0.ne').const_mul (discount s)
    have h2 := (((hasDerivAt_id' x).neg.exp).const_sub 1).log hxe.ne'
    have he : discount s / x - 1/(exp x - 1) =
        discount s * (1/x) - (-(exp (-x) * -1) / (1 - exp (-x))) := by
      rw [exp_neg]
      field_simp
    rw [he]
    exact h1.sub h2
  have hm : MonotoneOn f (Icc s t) := by
    have hi := interior_subset (s := Icc s t)
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    · exact fun x hx ↦ (hd x (hi hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (hi hx)).deriv]
      apply sub_nonneg.mpr
      rw [le_div_iff₀ (hs.trans_le (hi hx).1),div_mul_eq_mul_div,one_mul]
      exact discount_decreases hs (hi hx).1
  have h := hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  unfold f at h
  rw [log_div (hs.trans_le hst).ne' hs.ne']
  linarith only [h]

/-- The factor on the right is the better endpoint bound rescaled
to s, with no relaxation of the scalar functions. -/
theorem two_sided_endpoint {D B : ℝ} (hD : 0 < D)
    (hf : D ≤ log 2 * B) (hg : (exp D - 1) * -log (1 - exp (-D)) ≤ log 2 * B) :
    D * width (min D (log 2)) ≤ discount (min D (log 2)) * B := by
  have hL : 0 < log 2 := log_pos (by norm_num)
  by_cases h : D ≤ log 2
  · rw [min_eq_left h,width,discount,← mul_div_assoc,div_mul_eq_mul_div,
      div_le_div_iff₀ hL (sub_pos.mpr (one_lt_exp_iff.mpr hD))]
    linarith only [mul_le_mul_of_nonneg_left hg hD.le]
  · have hh : 1 - exp (-log 2) = 1/2 := by rw [exp_neg,exp_log (by norm_num)]; norm_num
    rw [min_eq_right (le_of_not_ge h),width,discount,hh,one_div,log_inv,neg_neg,
      div_self hL.ne',mul_one,exp_log (by norm_num),show (2:ℝ)-1=1 by norm_num,div_one]
    exact hf

/-- The interpolation cost grows at most logarithmically in the ratio of
the largest admissible rate to the actual rate. -/
theorem endpoint_interpolation {D B s : ℝ} (hs : 0 < s) (hsD : s ≤ D)
    (hsL : s ≤ log 2) (hf : D ≤ log 2 * B)
    (htop : D * width (min D (log 2)) ≤ discount (min D (log 2)) * B) :
    D * width s ≤ (1 + log (min D (log 2) / s)) * discount s * B := by
  let t := min D (log 2)
  have hst : s ≤ t := le_min hsD hsL
  have hD := hs.trans_le hsD
  have hL := hs.trans_le hsL
  have hB := pos_of_mul_pos_right (hD.trans_le hf) hL.le
  have hl := log_nonneg ((one_le_div hs).mpr hst)
  have hh : D * width t ≤ discount s * B :=
    htop.trans (mul_le_mul_of_nonneg_right (discount_decreases hs hst) hB.le)
  unfold width at hh ⊢
  rw [← mul_div_assoc,div_le_iff₀ hL] at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left (width_increment hs hst) hD.le,
    mul_le_mul_of_nonneg_right hf (mul_nonneg (discount_pos hs).le hl)]

open P358.Reduction

variable {n : ℕ} {P : V n → Prop} {s : ℝ}

/-- Sum of relative singleton gains. -/
def gainSum (P : V n → Prop) : ℝ :=
  ∑ i, (prob (Winner P {i}) - prob P) / prob P

lemma harper_pair (hm : Monotone P) (hp : 0 < prob P) :
    log (1/prob P) ≤ log 2 * gainSum P ∧
    (exp (log (1/prob P)) - 1) * -log (1 - exp (-log (1/prob P))) ≤ log 2 * gainSum P := by
  have ha := harper_singleton_gain_sum hm
  have hb := harper_complement_singleton_gain_sum hm
  simp_rw [density_agrees,coalition_agrees] at ha hb
  have he : exp (-log (1/prob P)) = prob P := by rw [one_div,log_inv,neg_neg,exp_log hp]
  rw [he,exp_log (one_div_pos.mpr hp),one_div,log_inv,gainSum,← Finset.sum_div,← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ hp]
    linarith only [ha]
  · rw [le_div_iff₀ hp]
    have hu := inv_mul_cancel₀ hp.ne'
    linarith only [hb,congrArg (fun x ↦ x * log (1 - prob P)) hu]

/-- Exact interpolation with both boundary estimates. For small D the
cost is a ratio of two logarithms, even if D/s is large. -/
theorem harper_ratio (hm : Monotone P) (hp : 0 < prob P) (hs : 0 < s)
    (hsD : s ≤ log (1/prob P)) :
    let t := min (log (1/prob P)) (log 2)
    log (1/prob P) * width s ≤ (width s / width t) * discount t * gainSum P := by
  let D := log (1/prob P)
  let t := min D (log 2)
  have hD : 0 < D := hs.trans_le hsD
  have ht : 0 < t := lt_min hD (log_pos (by norm_num))
  obtain ⟨hf,hg⟩ := harper_pair hm hp
  have hw := width_pos ht
  have he := two_sided_endpoint hD hf hg
  calc D * width s = width s / width t * (D * width t) := by field_simp
       _ ≤ width s / width t * (discount t * gainSum P) :=
         mul_le_mul_of_nonneg_left he (div_pos (width_pos hs) hw).le
       _ = _ := by rw [← mul_assoc]

/-- A logarithmic loss relative to the sharp derivative bound. -/
theorem harper_interpolation (hm : Monotone P) (hp : 0 < prob P) (hs : 0 < s)
    (hsD : s ≤ log (1/prob P)) (hsL : s ≤ log 2) :
    log (1/prob P) * width s ≤
      (1 + log (min (log (1/prob P)) (log 2) / s)) * discount s * gainSum P := by
  obtain ⟨hf,hg⟩ := harper_pair hm hp
  exact endpoint_interpolation hs hsD hsL hf (two_sided_endpoint (hs.trans_le hsD) hf hg)

lemma gain_cap (hp : 0 < prob P) (hs : 0 < s)
    (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    discount s * gainSum P ≤ n * s := by
  have hcap : gainSum P ≤ (n:ℝ) * (exp s - 1) := by
    calc gainSum P ≤ ∑ _i : Fin n, (exp s - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [div_le_iff₀ hp]
          linarith only [h i]
         _ = _ := by simp [mul_sub]
  have hx := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  refine (mul_le_mul_of_nonneg_left hcap (discount_pos hs).le).trans (le_of_eq ?_)
  unfold discount
  field_simp

/-- Uniform inequality with the precise ratio of endpoint functions. -/
theorem ratio_rate_bound (hm : Monotone P) (hp : 0 < prob P) (hs : 0 < s)
    (hsD : s ≤ log (1/prob P)) (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    let t := min (log (1/prob P)) (log 2)
    log (1/prob P) * width s ≤
      (width s / width t * (discount t / discount s)) * (n * s) := by
  let t := min (log (1/prob P)) (log 2)
  have ht : 0 < t := lt_min (hs.trans_le hsD) (log_pos (by norm_num))
  have hd := discount_pos hs
  have hw := width_pos ht
  refine (harper_ratio hm hp hs hsD).trans ?_
  have hmul := mul_le_mul_of_nonneg_left (gain_cap hp hs h)
      (mul_nonneg (div_pos (width_pos hs) hw).le (div_pos (discount_pos ht) hd).le)
  refine le_trans (le_of_eq ?_) hmul
  change width s / width t * discount t * gainSum P = _
  field_simp

/-- Uniform logarithmic loss, tending to zero excess as s approaches
the largest feasible rate. Only singleton controls are used. -/
theorem logarithmic_rate_bound (hm : Monotone P) (hp : 0 < prob P) (hs : 0 < s)
    (hsD : s ≤ log (1/prob P)) (hsL : s ≤ log 2)
    (h : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) :
    log (1/prob P) * width s ≤
      (1 + log (min (log (1/prob P)) (log 2) / s)) * (n * s) := by
  have hl := log_nonneg ((one_le_div hs).mpr (le_min hsD hsL))
  refine (harper_interpolation hm hp hs hsD hsL).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (gain_cap hp hs h) (by linarith)

end P358.Rate
