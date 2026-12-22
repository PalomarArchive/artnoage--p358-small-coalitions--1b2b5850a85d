module

public import Mathlib
public import P358Proof.Statements

@[expose] public section


/-!
# Low-density Boolean functions without influential `0.1 n` coalitions
(Bourgain P358, page-3 question)

Source: J. Bourgain, J. Kahn and G. Kalai, *Influential coalitions for Boolean
Functions*, arXiv:1409.3033v1 (2014), §1, paragraph after Theorem `prop3` (p. 3):
"could it be that there is some fixed `β` such that there are `f`'s with
`E f > n^{-β}` for which no `S` of size `0.1 n` has influence `Ω(1)`?"

For a Boolean function `f : {0,1}^n → {0,1}` and `S ⊆ [n]`, `E f` is the uniform
probability that `f = 1`, and
`I^+_S(f) = μ_{[n]\S}({u : ∃ v ∈ Ω(S), f(u,v)=1}) - E f`.
The theorem states the open possibility of a fixed `β > 0` and a family `f_n` with
`E f_n > n^{-β}` while every coalition of size `0.1 n` has influence tending to `0`
(uniformly, i.e. none has influence `Ω(1)`).

Conventions:
* Probability on `{0,1}^n = Fin n → Bool` is normalized counting measure.
* `0.1 n` is interpreted as `n / 10` in `ℕ` (the source suppresses floors).
* The density is also required to be at most `1/2`. Without an upper bound the
  constant function `1` (density `1`, all `I^+_S = 0`) satisfies the statement
  trivially. By KKL (Theorem 2.4 of the source) any family as below must in fact
  have density tending to `0`.
* "No `S` has influence `Ω(1)`" is expressed by requiring, for every `c > 0`, that
  `I^+_S(f_n) < c` for all such `S` and all sufficiently large `n`.
-/


/-! Product averages on a heterogeneous finite Boolean cube. -/

open Finset
noncomputable section
namespace P358

abbrev V (n : ℕ) := Fin n → Bool
abbrev Bias (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

/-- A constant bias on the cube. -/
def flat (n : ℕ) (b : ℝ) : Bias n := fun _ ↦ b

def Valid (p : Bias n) : Prop := ∀ i, p i ∈ Set.Icc (0 : ℝ) 1

lemma valid_flat {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : Valid (flat n b) := fun _ ↦ hb

lemma half (n : ℕ) : Valid (flat n (1 / 2)) := valid_flat (by constructor <;> norm_num)

def weight (p : Bias n) (x : V n) : ℝ :=
  ∏ i, if x i then p i else 1 - p i

def av (p : Bias n) (f : V n → ℝ) : ℝ :=
  ∑ x, weight p x * f x

def fair {n : ℕ} (f : V n → ℝ) := av (flat n (1 / 2)) f

def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

@[simp] lemma yes {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
@[simp] lemma no {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind, h]
lemma ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

lemma wt_nn {p : Bias n} (hp : Valid p) (x : V n) : 0 ≤ weight p x := by
  apply prod_nonneg
  intro i _
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

lemma av_mono' {p : Bias n} (hp : Valid p) {f g : V n → ℝ}
    (h : ∀ x, weight p x ≠ 0 → f x ≤ g x) : av p f ≤ av p g := by
  apply sum_le_sum
  intro x _
  by_cases hx : weight p x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (h x hx) (wt_nn hp x)

lemma av_mono {p : Bias n} (hp : Valid p) {f g : V n → ℝ} (h : ∀ x, f x ≤ g x) :
    av p f ≤ av p g := av_mono' hp fun x _ ↦ h x

lemma av_nn {p : Bias n} (hp : Valid p) {f : V n → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ av p f := sum_nonneg fun x _ ↦ mul_nonneg (wt_nn hp x) (h x)

lemma av_add (p : Bias n) (f g : V n → ℝ) :
    av p (fun x ↦ f x + g x) = av p f + av p g := by simp [av, mul_add, sum_add_distrib]

lemma av_mul (p : Bias n) (r : ℝ) (f : V n → ℝ) :
    av p (fun x ↦ r * f x) = r * av p f := by
  simp only [av, mul_sum]
  exact sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

lemma av_sum {ι : Type} (p : Bias n) (s : Finset ι) (f : ι → V n → ℝ) :
    av p (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, av p (f i) := by
  simp only [av, mul_sum]
  rw [sum_comm]

lemma av_comm {m : ℕ} (p : Bias n) (q : Bias m) (f : V n → V m → ℝ) :
    av p (fun x ↦ av q (f x)) = av q (fun y ↦ av p fun x ↦ f x y) := by
  simp only [av, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

lemma av_zero (p : Bias 0) (f : V 0 → ℝ) : av p f = f Fin.elim0 := by
  simp [av, weight]
  exact congrArg f (Subsingleton.elim _ _)

lemma av_succ (p : Bias (n + 1)) (f : V (n + 1) → ℝ) :
    av p f = (1 - p 0) * av (p ∘ Fin.succ) (fun x ↦ f (Fin.cons false x)) +
      p 0 * av (p ∘ Fin.succ) (fun x ↦ f (Fin.cons true x)) := by
  unfold av
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) ↦ Bool), Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp [Fin.consEquiv, weight, Fin.prod_univ_succ, mul_sum, mul_assoc]

@[simp] lemma av_const (p : Bias n) (r : ℝ) : av p (fun _ ↦ r) = r := by
  induction n with
  | zero => exact av_zero _ _
  | succ n ih => rw [av_succ, ih]; ring

lemma fair_ind (f : V n → Prop) :
    fair (fun x ↦ ind (f x)) = OMA.S_bourgain_p358.cubeProb f := by
  classical
  have hw (x : V n) : weight (flat n (1/2)) x = (1 / 2 : ℝ)^n := by
    have e (i : Fin n) : (if x i then flat n (1 / 2) i else 1 - flat n (1 / 2) i)
        = 1/2 := by unfold flat; split <;> norm_num
    simp only [weight, e, prod_const, card_univ, Fintype.card_fin]
  simp only [fair, av, hw, ← mul_sum, OMA.S_bourgain_p358.cubeProb, ind]
  rw [← sum_filter]
  simp [div_eq_mul_inv, mul_comm]

end P358

end

/-! Independent masks and fair input strings. -/

noncomputable section
namespace P358
open Finset
variable {n : ℕ} {b : ℝ}

/-- The outer argument of the integrand is the mask. -/
def pair (b : ℝ) (f : V n → V n → ℝ) : ℝ :=
  av (flat n b) fun u ↦ fair (f u)

lemma pair_nn (hb : b ∈ Set.Icc (0 : ℝ) 1) {f : V n → V n → ℝ}
    (h : ∀ u x, 0 ≤ f u x) : 0 ≤ pair b f :=
  av_nn (valid_flat hb) fun u ↦ av_nn (half n) (h u)

lemma pair_mono (hb : b ∈ Set.Icc (0 : ℝ) 1) {f g : V n → V n → ℝ}
    (h : ∀ u x, f u x ≤ g u x) : pair b f ≤ pair b g :=
  av_mono (valid_flat hb) fun u ↦ av_mono (half n) (h u)

lemma pair_add (f g : V n → V n → ℝ) :
    pair b (fun u x ↦ f u x + g u x) = pair b f + pair b g := by
  simp only [pair, fair, av_add]

lemma pair_mul (c : ℝ) (f : V n → V n → ℝ) :
    pair b (fun u x ↦ c * f u x) = c * pair b f := by
  simp only [pair, fair, av_mul]

lemma pair_sum {ι : Type} (s : Finset ι) (f : ι → V n → V n → ℝ) :
    pair b (fun u x ↦ ∑ i ∈ s, f i u x) = ∑ i ∈ s, pair b (f i) := by
  simp only [pair, fair, av_sum]

lemma fair_succ (f : V (n+1) → ℝ) :
    fair f = (fair (fun x ↦ f (Fin.cons false x)) + fair (fun x ↦ f (Fin.cons true x)))/2 := by
  unfold fair
  rw [av_succ]
  unfold flat
  simp only [Function.comp_def]
  ring

def step (b : ℝ) (g : Bool → Bool → ℝ) :=
  (1-b) * ((g false false + g false true)/2) + b * ((g true false + g true true)/2)

lemma pair_succ (f : V (n+1) → V (n+1) → ℝ) :
    pair b f = step b (fun i j ↦ pair b (fun u x ↦ f (Fin.cons i u) (Fin.cons j x))) := by
  unfold pair step
  rw [av_succ]
  simp only [fair_succ, div_eq_inv_mul, av_mul, av_add, flat, Function.comp_def]
  rfl

lemma step_mono (hb : b ∈ Set.Icc (0 : ℝ) 1) {f g : Bool → Bool → ℝ}
    (h : ∀ i j, f i j ≤ g i j) : step b f ≤ step b g := by
  unfold step
  have hn := sub_nonneg.mpr hb.2
  have hp := hb.1
  gcongr <;> apply h

private lemma cs (hb : b ∈ Set.Icc (0 : ℝ) 1) (f g : V n → V n → ℝ) :
    pair b (fun u x ↦ f u x * g u x) ^ 2 ≤
      pair b (fun u x ↦ f u x ^ 2) * pair b (fun u x ↦ g u x ^ 2) := by
  let a := pair b (fun u x ↦ f u x ^ 2)
  let c := pair b (fun u x ↦ g u x ^ 2)
  let d := pair b (fun u x ↦ f u x * g u x)
  have he (t : ℝ) : 0 ≤ a * (t * t) + 2*d*t + c := by
    have h := pair_nn (n := n) hb (f := fun u x ↦ (t*t) * f u x ^ 2 +
      (2*t)*(f u x * g u x) + g u x ^ 2) fun u x ↦ by
        nlinarith only [sq_nonneg (t*f u x + g u x)]
    rw [pair_add, pair_add, pair_mul, pair_mul] at h
    unfold a c d
    linarith
  have h := discrim_le_zero he
  unfold discrim at h
  change d^2 ≤ a*c
  linarith

lemma pair_l2 (hb : b ∈ Set.Icc (0 : ℝ) 1) {f g : V n → V n → ℝ}
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : pair b (fun u x ↦ f u x ^ 2) ≤ a^2)
    (hg : pair b (fun u x ↦ g u x ^ 2) ≤ c^2)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pair b (fun u x ↦ ((1-t)*f u x + t*g u x)^2) ≤ ((1-t)*a+t*c)^2 := by
  have hc' : pair b (fun u x ↦ f u x * g u x) ≤ a*c := by
    have h := (cs hb f g).trans (mul_le_mul hf hg (pair_nn hb fun _ _ ↦ sq_nonneg _)
      (sq_nonneg _))
    apply le_of_sq_le_sq _ (mul_nonneg ha hc)
    rwa [mul_pow]
  have e (u x : V n) : ((1-t)*f u x + t*g u x)^2 =
      (1-t)^2*f u x^2 + (2*(1-t)*t)*(f u x * g u x) + t^2*g u x^2 := by ring
  simp only [e, pair_add, pair_mul]
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left hg (sq_nonneg t),
    mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2*(1-t)*t)]

end P358

end

/-! The two-point estimate needed for Boolean small-set expansion. -/
noncomputable section
namespace P358
open Real Set

private lemma rising {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f 0 ≤ f t := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf ?_ ?_ (left_mem_Icc.mpr zero_le_one) ht ht.1
  · rw [interior_Icc]
    intro x hx
    obtain ⟨_, _, h⟩ := hd x hx
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨_, h, hd'⟩ := hd x hx
    rwa [hd'.deriv]

private lemma powers {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hr : r ≤ 0) :
    2 ≤ (1+t)^r + (1-t)^r := by
  have hp : 0 < 1+t := by linarith [ht.1]
  have hm : 0 < 1-t := by linarith [ht.2]
  have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hp hm)
    (show (1+t)*(1-t) ≤ 1 by nlinarith [sq_nonneg t]) hr
  rw [Real.mul_rpow hp.le hm.le] at h
  have ha := Real.rpow_nonneg hp.le r
  have hb := Real.rpow_nonneg hm.le r
  nlinarith [sq_nonneg ((1+t)^r - (1-t)^r)]

private lemma slope {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hr' : r ≤ 1) :
    2*r*t ≤ (1+t)^r - (1-t)^r := by
  let f (z : ℝ) := (1+z)^r - (1-z)^r - 2*r*z
  have hc : ContinuousOn f (Icc 0 1) := by
    unfold f
    exact (((continuous_const.add continuous_id').rpow_const (fun _ ↦ Or.inr hr.le)).sub
      ((continuous_const.sub continuous_id').rpow_const (fun _ ↦ Or.inr hr.le)) |>.sub
      (continuous_const.mul continuous_id')).continuousOn
  have h : f 0 ≤ f t := by
    apply rising hc _ ht
    intro x hx
    have d₁ := ((hasDerivAt_id' x).const_add 1).rpow_const (p := r)
      (Or.inl (by dsimp; linarith [hx.1]))
    have d₂ := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := r)
      (Or.inl (by dsimp; linarith [hx.2]))
    refine ⟨_, ?_, (d₁.sub d₂).sub ((hasDerivAt_id' x).const_mul (2*r))⟩
    nlinarith [mul_le_mul_of_nonneg_left (powers hx (sub_nonpos.mpr hr')) hr.le]
  simp [f] at h
  linarith

private lemma unit {t q : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hq : 1 < q) (hq' : q ≤ 2) :
    (1+(q-1)*t^2)^(q/2) ≤ ((1+t)^q + (1-t)^q)/2 := by
  let f (z : ℝ) := (1+z)^q + (1-z)^q - q*(q-1)*z^2
  have hc : ContinuousOn f (Icc 0 1) := by
    unfold f
    have hq0 : 0 ≤ q := by linarith
    exact (((continuous_const.add continuous_id').rpow_const (fun _ ↦ Or.inr hq0)).add
      ((continuous_const.sub continuous_id').rpow_const (fun _ ↦ Or.inr hq0)) |>.sub
      (continuous_const.mul (continuous_id'.pow 2))).continuousOn
  have h : f 0 ≤ f t := by
    apply rising hc _ ht
    intro x hx
    have d₁ := ((hasDerivAt_id' x).const_add 1).rpow_const (p := q) (Or.inr hq.le)
    have d₂ := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := q) (Or.inr hq.le)
    refine ⟨_, ?_, (d₁.add d₂).sub (((hasDerivAt_id' x).pow 2).const_mul (q*(q-1)))⟩
    norm_num
    have hs := slope (Ioo_subset_Icc_self hx) (sub_pos.mpr hq) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ q)]
  norm_num [f] at h
  have hq1 := sub_nonneg.mpr hq.le
  have h0 := mul_nonneg hq1 (sq_nonneg t)
  apply (rpow_one_add_le_one_add_mul_self (s := (q-1)*t^2) (by linarith) (by linarith : 0 ≤ q/2)
    (by linarith)).trans
  linarith



private lemma scaled {a d q : ℝ} (hd : 0 ≤ d) (ha : d ≤ a) (hq : 1 < q) (hq' : q ≤ 2) :
    (a^2 + (q-1)*d^2)^(q/2) ≤ ((a+d)^q + (a-d)^q)/2 := by
  have ha0 := hd.trans ha
  rcases ha0.eq_or_lt with h | h
  · have hd0 : d = 0 := by linarith
    simp [← h, hd0, Real.zero_rpow (by linarith : q / 2 ≠ 0), Real.zero_rpow (by linarith : q ≠ 0)]
  have t : d/a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hd h.le, (div_le_one h).mpr ha⟩
  have e : (a^2)^(q/2) = a^q := by
    rw [← Real.rpow_natCast_mul h.le]
    norm_num
    ring_nf
  have ep : a*(1+d/a) = a+d := by field_simp
  have em : a*(1-d/a) = a-d := by field_simp
  have es : a^2*(1+(q-1)*(d/a)^2) = a^2+(q-1)*d^2 := by field_simp
  rw [← es, ← ep, ← em, Real.mul_rpow (sq_nonneg a)
      (by have := sub_nonneg.mpr hq.le; positivity), e,
    Real.mul_rpow h.le (by linarith [t.1] : 0 ≤ 1 + d/a),
    Real.mul_rpow h.le (by linarith [t.2] : 0 ≤ 1 - d/a)]
  rw [← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (unit t hq hq') (Real.rpow_nonneg h.le q)

lemma two_point {a d q : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hq : 1 < q) (hq' : q ≤ 2) :
    ((a+d)/2)^2 + (q-1)*((a-d)/2)^2 ≤ ((a^q + d^q)/2)^(2/q) := by
  have h : (((a+d)/2)^2 + (q-1)*((a-d)/2)^2)^(q/2) ≤ (a^q+d^q)/2 := by
    rcases le_total d a with h|h
    · have h' := scaled (a := (a+d)/2) (d := (a-d)/2) (by linarith) (by linarith) hq hq'
      rwa [show (a+d)/2+(a-d)/2=a by ring, show (a+d)/2-(a-d)/2=d by ring] at h'
    · have h' := scaled (a := (a+d)/2) (d := (d-a)/2) (by linarith) (by linarith) hq hq'
      rwa [show (a+d)/2+(d-a)/2=d by ring, show (a+d)/2-(d-a)/2=a by ring,
        show ((d-a)/2)^2 = ((a-d)/2)^2 by ring, add_comm (d^q)] at h'
  have hn := sub_nonneg.mpr hq.le
  have hx : 0 ≤ ((a+d)/2)^2 + (q-1)*((a-d)/2)^2 := by positivity
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h (by positivity : 0 ≤ 2 / q)
  rwa [← Real.rpow_mul hx, show q/2*(2/q)=1 by field_simp, Real.rpow_one] at h'

end P358

end

/-! Two observations of a fair input. In the increasing case the mask is hidden. -/
noncomputable section
namespace P358
open Real Set
variable {n : ℕ} {b : ℝ}

/-- The posterior probability of a one, given the observation in a single coordinate. -/
def bit (up : Bool) (b : ℝ) (u x : Bool) : ℝ :=
  if up then (if u || x then 1/(1+b) else 0)
  else if u then 1/2 else if x then 1 else 0

def post (up : Bool) (b : ℝ) (u x : V n) : Bias n := fun i ↦ bit up b (u i) (x i)

/-- The exponent in the two-point inequality. -/
def expo (up : Bool) (b : ℝ) : ℝ := if up then 2/(1+b) else 2-b

def gain (up : Bool) (b : ℝ) : ℝ := if up then b else b/(2-b)

lemma expo_bounds (up : Bool) (hb : b ∈ Ioo (0 : ℝ) 1) :
    1 < expo up b ∧ expo up b ≤ 2 := by
  have hp := hb.1
  cases up
  · simp only [expo, Bool.false_eq_true, if_false]
    constructor <;> linarith [hb.2]
  · have h : 0 < 1+b := by linarith
    simp only [expo, if_true, lt_div_iff₀ h, div_le_iff₀ h]
    constructor <;> linarith [hb.2]

lemma gain_eq (up : Bool) (hb : b ∈ Ioo (0 : ℝ) 1) :
    2/expo up b = 1 + gain up b := by
  have h : 0 < 2-b := by linarith [hb.2]
  cases up <;> simp [expo, gain]
  field_simp
  ring

lemma bit_ok (up : Bool) (hb : 0 ≤ b) (u x : Bool) :
    bit up b u x ∈ Icc (0 : ℝ) 1 := by
  have h : 0 < 1 + b := by linarith
  cases up <;> cases u <;> cases x <;>
    norm_num [bit, Set.mem_Icc, div_le_iff₀ h, le_div_iff₀ h] <;>
      exact ⟨h.le, inv_le_one_of_one_le₀ (by linarith)⟩

lemma bit_avg (up : Bool) (hb : 0 < b) (a c : ℝ) :
    step b (fun u x ↦ ((1-bit up b u x)*a + bit up b u x*c)^2) =
    ((a+c)/2)^2 + (expo up b - 1)*((a-c)/2)^2 := by
  cases up
  · norm_num [bit, step, expo]; ring
  · have h : 0 < 1+b := by linarith
    norm_num [bit, step, expo]
    field_simp
    ring

def prob (P : V n → Prop) : ℝ := fair fun x ↦ ind (P x)

lemma prob_nn (P : V n → Prop) : 0 ≤ prob P := av_nn (half n) fun _ ↦ ind_nn _

def score (up : Bool) (b : ℝ) (P : V n → Prop) (u x : V n) : ℝ :=
  av (post up b u x) fun y ↦ ind (P y)

def sectionAt (P : V (n+1) → Prop) (j : Bool) (x : V n) := P (Fin.cons j x)

lemma score_succ (up : Bool) (b : ℝ) (P : V (n+1) → Prop) (i j : Bool) (u x : V n) :
    score up b P (Fin.cons i u) (Fin.cons j x) =
    (1-bit up b i j)*score up b (sectionAt P false) u x +
    bit up b i j * score up b (sectionAt P true) u x := by
  unfold score
  rw [av_succ]
  simp only [post, Function.comp_def, Fin.cons_zero, Fin.cons_succ, sectionAt]
  rfl

/-- Boolean small-set expansion for both observation laws. -/
lemma expansion (up : Bool) (hb : b ∈ Ioo (0 : ℝ) 1) (P : V n → Prop) :
    pair b (fun u x ↦ (score up b P u x)^2) ≤ (prob P)^(2 / expo up b) := by
  have hq := expo_bounds up hb
  have hq0 : 0 < expo up b := by linarith [hq.1]
  induction n with
  | zero =>
    simp only [pair, prob, fair, score, av_zero]
    by_cases h : P Fin.elim0
    · simp [yes h]
    · simp [no h, Real.zero_rpow (by positivity : 2 / expo up b ≠ 0)]
  | succ n ih =>
    let q := expo up b
    let a (j : Bool) := prob (sectionAt P j) ^ q⁻¹
    have han (j) : 0 ≤ a j := Real.rpow_nonneg (prob_nn _) _
    have ha (j) : a j ^ q = prob (sectionAt P j) :=
      Real.rpow_inv_rpow (prob_nn _) hq0.ne'
    have hsq (j) : a j ^ 2 = prob (sectionAt P j)^(2 / expo up b) := by
      unfold a q
      rw [← Real.rpow_mul_natCast (prob_nn _)]
      norm_num
      rw [div_eq_mul_inv, mul_comm]
    have hi (j) : pair b (fun u x ↦ (score up b (sectionAt P j) u x)^2) ≤ a j ^ 2 := by
      rw [hsq]
      exact ih _
    rw [pair_succ]
    simp only [score_succ]
    refine le_trans (step_mono (Ioo_subset_Icc_self hb) (g := fun i j ↦
      ((1-bit up b i j)*a false + bit up b i j*a true)^2) fun i j ↦
      pair_l2 (Ioo_subset_Icc_self hb) (han false) (han true) (hi false) (hi true)
        (bit_ok up hb.1.le i j)) ?_
    rw [bit_avg up hb.1]
    have h := two_point (han false) (han true) hq.1 hq.2
    rw [ha, ha] at h
    unfold prob
    rw [fair_succ]
    exact h

end P358

end

/-! Masked Hamming distance to a nonempty family. -/
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {s : ℝ}

def support (u : V n) : Finset (Fin n) := univ.filter fun i ↦ u i = true

@[simp] lemma mem_support (u : V n) (i : Fin n) : i ∈ support u ↔ u i = true := by
  simp [support]

def edits (u x z : V n) : Finset (Fin n) :=
  univ.filter fun i ↦ u i = false ∧ x i ≠ z i

lemma contains {P : V n → Prop} (hp : 0 < prob P) : ∃ z, P z := by
  by_contra! h
  simp [prob, fair, no (h _)] at hp

lemma minimum {P : V n → Prop} (hp : 0 < prob P) (u x : V n) :
    ∃ z, P z ∧ ∀ y, P y → (edits u x z).card ≤ (edits u x y).card := by
  classical
  obtain ⟨z, hz⟩ := contains hp
  obtain ⟨m, hm, he⟩ := exists_min_image (univ.filter P) (fun y ↦ (edits u x y).card)
    ⟨z, by simp [hz]⟩
  exact ⟨m, (mem_filter.mp hm).2, fun y hy ↦ he y (by simp [hy])⟩

def best (P : V n → Prop) (u x : V n) : V n := by
  classical
  exact if h : 0 < prob P then (minimum h u x).choose else x

lemma best_spec {P : V n → Prop} (hp : 0 < prob P) (u x : V n) :
    P (best P u x) ∧ ∀ y, P y → (edits u x (best P u x)).card ≤ (edits u x y).card := by
  rw [best, dif_pos hp]
  exact (minimum hp u x).choose_spec

def repair (P : V n → Prop) (u x : V n) := edits u x (best P u x)

lemma edits_cons (i j k : Bool) (u x z : V n) :
    (edits (Fin.cons i u) (Fin.cons j x) (Fin.cons k z)).card =
    (if i = false ∧ j ≠ k then 1 else 0) + (edits u x z).card := by
  simp only [edits, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def energy (P : V n → Prop) (s : ℝ) (u x : V n) :=
  ((1+s)/(1-s)) ^ (repair P u x).card

lemma child {P : V (n+1) → Prop} (hp : 0 < prob P) (hs : s ∈ Ioo (0 : ℝ) 1)
    (k : Bool) (hk : 0 < prob (sectionAt P k))
    (ih : prob (sectionAt P k) * pair s (energy (sectionAt P k) s) ≤ 1) (i j : Bool) :
    pair s (fun u x ↦ energy P s (Fin.cons i u) (Fin.cons j x)) ≤
      (if i = false ∧ j ≠ k then (1+s)/(1-s) else 1) / prob (sectionAt P k) := by
  let t := (1+s)/(1-s)
  have ht : 1 ≤ t := (one_le_div (by linarith [hs.2])).mpr (by linarith [hs.1])
  let a := if i = false ∧ j ≠ k then t else 1
  have ha : 0 ≤ a := by unfold a; split <;> linarith
  refine le_trans (b := pair s (n := n) (fun u x ↦ a * energy (sectionAt P k) s u x)) ?_ ?_
  · apply pair_mono (Ioo_subset_Icc_self hs)
    intro u x
    let z := best (sectionAt P k) u x
    have hz : P (Fin.cons k z) := (best_spec hk u x).1
    have he := (best_spec hp (Fin.cons i u) (Fin.cons j x)).2 _ hz
    rw [edits_cons] at he
    unfold energy repair
    refine le_trans (pow_le_pow_right₀ ht he) ?_
    rw [pow_add]
    change t ^ (if i = false ∧ j ≠ k then (1 : ℕ) else 0) * t ^ (edits u x z).card ≤
      a * t ^ (edits u x z).card
    unfold a
    split <;> simp
  · rw [pair_mul]
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀' hk).mpr ih) ha
    rwa [mul_one_div] at h

private lemma combine {a c x y z w : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    (hc : 0 < c) (hac : a ≤ c) (hx : 0 < a → x ≤ 1/a)
    (hx' : x ≤ ((1+s)/(1-s))/c) (hy : y ≤ 1/c) (hz : z ≤ 1/c) (hw : w ≤ 1/c) :
    (a+c)/2*((1-s)*((x+y)/2)+s*((z+w)/2)) ≤ 1 := by
  have hp := hs.1
  have hm := sub_pos.mpr hs.2
  have h : (a+c)/2*((1-s)*((x+y)/2)+s*((z+w)/2)) ≤
      (a+c)/4*((1-s)*x+(1+s)/c) := by
    have h1 := mul_le_mul_of_nonneg_left hy hm.le
    have h2 := mul_le_mul_of_nonneg_left hz hp.le
    have h3 := mul_le_mul_of_nonneg_left hw hp.le
    rw [show (a+c)/4*((1-s)*x+(1+s)/c) =
      (a+c)/2*((1-s)*((x+1/c)/2)+s*((1/c+1/c)/2)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  apply h.trans
  by_cases h0 : c*(1-s) ≤ a*(1+s)
  · have hp' : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hc hm) h0) (by linarith)
    apply le_trans (b := (a+c)/4*((1-s)*(1/a)+(1+s)/c))
    · gcongr; exact hx hp'
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr h0)]
  · push Not at h0
    have h1 := mul_le_mul_of_nonneg_left hx' hm.le
    rw [show (1-s)*((1+s)/(1-s)/c) = (1+s)/c by field_simp] at h1
    apply le_trans (b := (a+c)/4*((1+s)/c+(1+s)/c))
    · gcongr
    field_simp
    linarith



lemma moment (P : V n → Prop) (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 0 < prob P) :
    prob P * pair s (energy P s) ≤ 1 := by
  induction n with
  | zero =>
    have hp0 : P Fin.elim0 := by
      obtain ⟨z, hz⟩ := contains hp
      rwa [Subsingleton.elim z Fin.elim0] at hz
    simp [pair, prob, fair, av_zero, energy, repair, edits, yes hp0]
  | succ n ih =>
    have e : prob P = (prob (sectionAt P false) + prob (sectionAt P true))/2 :=
      fair_succ _
    have c := child hp hs
    rw [e] at hp ⊢
    rw [pair_succ]
    unfold step
    rcases le_total (prob (sectionAt P false)) (prob (sectionAt P true)) with h|h
    · have hp' : 0 < prob (sectionAt P true) := by linarith
      have h' := c true hp' (ih _ hp')
      apply combine hs (prob_nn _) hp' h
      · intro hh
        simpa only [ne_eq, not_true_eq_false, and_false, if_false] using
          c false hh (ih _ hh) false false
      · simpa only [Bool.false_eq_true, ne_eq, not_false_eq_true, and_self, if_true] using
          h' false false
      · simpa using h' false true
      · simpa using h' true false
      · simpa using h' true true
    · have hp' : 0 < prob (sectionAt P false) := by linarith
      have h' := c false hp' (ih _ hp')
      rw [add_comm (prob _), add_comm (pair _ _)]
      apply combine hs (prob_nn _) hp' h
      · intro hh
        simpa using c true hh (ih _ hh) false true
      · simpa using h' false true
      · simpa using h' false false
      · simpa using h' true false
      · simpa using h' true true

/-- Linear cost obtained from the exponential moment by the tangent bound for log. -/
lemma expected_cost (P : V n → Prop) (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 0 < prob P) :
    s * pair s (fun u x ↦ ((repair P u x).card : ℝ)) ≤ -log (prob P) := by
  have hm := moment P hs hp
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  have hlog : s ≤ log ((1+s)/(1-s)) := by
    rw [log_div (by positivity) hs1.ne']
    linarith [Real.log_le_sub_one_of_pos hs1, Real.log_nonneg (by linarith : 1 ≤ 1+s)]
  have he (u x : V n) : log (prob P) + 1 + s * (repair P u x).card ≤
      prob P * energy P s u x := by
    have ht : 0 < (1+s)/(1-s) := by positivity
    have h := Real.log_le_sub_one_of_pos (mul_pos hp (pow_pos ht (repair P u x).card))
    rw [log_mul hp.ne' (by positivity), log_pow] at h
    unfold energy
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (repair P u x).card)]
  have h := pair_mono (Ioo_subset_Icc_self hs) he
  rw [pair_add, pair_mul, pair_mul] at h
  simp only [pair, fair, av_const] at h hm ⊢
  linarith

end P358

end

/-! A sharper mean bound by the two-point subgaussian estimate. -/
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {s : ℝ}

def cost (P : V n → Prop) (u x : V n) : ℝ := (repair P u x).card

private lemma cost_child {P : V (n+1) → Prop} (hp : 0 < prob P) (hs : s ∈ Ioo (0 : ℝ) 1)
    (k : Bool) (hk : 0 < prob (sectionAt P k)) (i j : Bool) :
    pair s (fun u x ↦ cost P (Fin.cons i u) (Fin.cons j x)) ≤
      (if i = false ∧ j ≠ k then 1 else 0) + pair s (cost (sectionAt P k)) := by
  let c : ℝ := if i = false ∧ j ≠ k then 1 else 0
  have he : pair s (n := n) (fun _ _ ↦ c) = c := by simp [pair, fair]
  refine le_trans (b := pair s (n := n) (fun u x ↦ c + cost (sectionAt P k) u x)) ?_ ?_
  · apply pair_mono (Ioo_subset_Icc_self hs)
    intro u x
    let z := best (sectionAt P k) u x
    have hz : P (Fin.cons k z) := (best_spec hk u x).1
    have h := (best_spec hp (Fin.cons i u) (Fin.cons j x)).2 _ hz
    rw [edits_cons] at h
    unfold c cost repair
    exact_mod_cast h
  · rw [pair_add, he]

private lemma cosh_step {x y : ℝ} (h : y ≤ x) (h' : x ≤ 1+y) (s : ℝ) :
    (exp (-4*s*x) + exp (-4*s*y))/2 ≤
      exp (-4*s*((1-s)*((x+y)/2)+s*y)) := by
  let t := 2*s*(x-y)
  let m := -2*s*(x+y)
  have he : (exp (-4*s*x) + exp (-4*s*y))/2 = exp m * cosh t := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← exp_add, ← exp_add]
    rw [show m+t = -4*s*y by unfold m t; ring, show m + -t = -4*s*x by unfold m t; ring]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (exp_pos m).le).trans ?_
  rw [← exp_add, exp_le_exp]
  unfold m t
  nlinarith only [mul_nonneg (sq_nonneg s)
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'))]

private lemma combine_cost {a c x v z w y : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ha : a ≤ exp (-4*s*x)) (hc : c ≤ exp (-4*s*y)) (hac : a ≤ c)
    (hx : x ≤ 1+y) (hv : v ≤ y) (hz : z ≤ y) (hw : w ≤ y) :
    (a+c)/2 ≤ exp (-4*s*((1-s)*((x+v)/2)+s*((z+w)/2))) := by
  have h : a ≤ exp (-4*s*max x y) := by
    rcases le_total x y with hh|hh
    · rw [max_eq_right hh]; exact hac.trans hc
    · rw [max_eq_left hh]; exact ha
  have hm := (le_add_of_nonneg_left zero_le_one : y ≤ 1+y)
  refine (div_le_div_of_nonneg_right (add_le_add h hc) (by norm_num : (0 : ℝ) ≤ 2)).trans
    ((cosh_step (le_max_right x y) (max_le hx hm) s).trans ?_)
  rw [exp_le_exp]
  apply mul_le_mul_of_nonpos_left _ (by nlinarith [hs.1])
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  apply add_le_add
  · gcongr; exact le_max_left _ _
  · exact mul_le_mul_of_nonneg_left (by linarith) hs0.le

lemma sharp_cost (P : V n → Prop) (hs : s ∈ Ioo (0 : ℝ) 1) :
    prob P ≤ exp (-4*s*pair s (cost P)) := by
  induction n with
  | zero =>
    simp only [prob, pair, fair, av_zero, cost, repair, edits]
    by_cases h : P Fin.elim0 <;> simp [h]
  | succ n ih =>
    by_cases hp : 0 < prob P
    · have he : prob P = (prob (sectionAt P false) + prob (sectionAt P true))/2 := fair_succ _
      have h := cost_child hp hs
      have selfBound (j : Bool) : prob (sectionAt P j) ≤ exp (-4*s*
          pair s (fun u x ↦ cost P (Fin.cons false u) (Fin.cons j x))) := by
        by_cases hj : 0 < prob (sectionAt P j)
        · apply (ih (sectionAt P j)).trans
          rw [exp_le_exp]
          apply mul_le_mul_of_nonpos_left _ (by nlinarith [hs.1])
          simpa using h j hj false j
        · exact (le_of_not_gt hj).trans (exp_pos _).le
      rw [he] at hp ⊢
      rw [pair_succ]
      unfold step
      rcases le_total (prob (sectionAt P false)) (prob (sectionAt P true)) with e|e
      · have hb := h true (by linarith)
        apply combine_cost hs (selfBound false) (ih (sectionAt P true)) e
        · simpa using hb false false
        · simpa using hb false true
        · simpa using hb true false
        · simpa using hb true true
      · have hb := h false (by linarith)
        rw [add_comm (prob _), add_comm (pair _ _)]
        apply combine_cost hs (selfBound true) (ih (sectionAt P false)) e
        · simpa using hb false true
        · simpa using hb false false
        · simpa using hb true false
        · simpa using hb true true
    · exact (le_of_not_gt hp).trans (exp_pos _).le

end P358

end

/-! Keeping both the cost and the number of fixed coordinates under control. -/
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {s b : ℝ}

lemma av_size (n : ℕ) (b : ℝ) :
    av (flat n b) (fun u ↦ ((support u).card : ℝ)) = b * n := by
  induction n with
  | zero => simp [av_zero, support]
  | succ n ih =>
    have e (i : Bool) (x : V n) : ((support (Fin.cons i x)).card : ℝ) =
        (if i then 1 else 0) + (support x).card := by
      simp only [support, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      push_cast
      split <;> rfl
    rw [av_succ, show flat (n+1) b ∘ Fin.succ = flat n b from rfl]
    simp only [e, av_add, av_const, ih, Bool.false_eq_true, if_false, if_true, flat]
    push_cast
    ring

/-- Probability of the mask size falling in the prescribed budget. -/
def mass (n : ℕ) (b r : ℝ) := av (flat n b) fun u ↦ ind ((support u).card ≤ r)

lemma mass_lower (hb : b ∈ Icc (0 : ℝ) 1) {r : ℝ} (_hr : 0 ≤ r) :
    r ≤ r * mass n b r + b*n := by
  have h := av_mono (n := n) (valid_flat hb) (f := fun _ ↦ r)
    (g := fun u ↦ r * ind ((support u).card ≤ r) + (support u).card) fun u ↦ by
      by_cases h : ((support u).card : ℝ) ≤ r
      · rw [yes h, mul_one]
        exact le_add_of_nonneg_right (by positivity)
      · rw [no h, mul_zero, zero_add]
        exact (lt_of_not_ge h).le
  rwa [av_const, av_add, av_mul, av_size] at h

lemma select_mask (hb : b ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r)
    (g : V n → ℝ) (hg : ∀ u, 0 ≤ g u) :
    ∃ u, ((support u).card : ℝ) ≤ r ∧ mass n b r * g u ≤ av (flat n b) g := by
  classical
  let T := univ.filter (fun u : V n ↦ ((support u).card : ℝ) ≤ r)
  have hT : T.Nonempty := ⟨fun _ ↦ false, mem_filter.mpr ⟨mem_univ _, by simpa [support] using hr⟩⟩
  obtain ⟨v,hv,he⟩ := exists_min_image T g hT
  refine ⟨v, (mem_filter.mp hv).2, ?_⟩
  rw [mul_comm, mass, ← av_mul]
  apply av_mono (valid_flat hb)
  intro u
  by_cases hu : ((support u).card : ℝ) ≤ r
  · rw [yes hu, mul_one]
    exact he u (by simp [T, hu])
  · rw [no hu, mul_zero]
    exact hg _

def budget (P : V n → Prop) (s : ℝ) := -log (prob P) / (2*s)

lemma preliminary (P : V n → Prop) (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 0 < prob P) (hn : 0 < n) :
    ∃ u, ((support u).card : ℝ) ≤ 2*s*n ∧ fair (cost P u) ≤ budget P s := by
  have hs0 := hs.1
  have hv := Ioo_subset_Icc_self hs
  have hr : 0 < 2*s*n := by positivity
  have hn' (u : V n) : 0 ≤ fair (cost P u) := av_nn (half n) fun x ↦ Nat.cast_nonneg _
  obtain ⟨u,hu,he⟩ := select_mask hv hr.le (fun u ↦ fair (cost P u)) hn'
  refine ⟨u, hu, ?_⟩
  have hm : 1/2 ≤ mass n s (2*s*n) := by
    apply le_of_mul_le_mul_left _ hr
    linarith [mass_lower (n := n) hv hr.le]
  have h₁ := (mul_le_mul_of_nonneg_right hm (hn' u)).trans he
  have h₂ := (log_le_iff_le_exp hp).mpr (sharp_cost P hs)
  unfold budget
  rw [le_div_iff₀ (by positivity)]
  unfold pair at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hs0.le, h₂]

def freq (P : V n → Prop) (u : V n) (i : Fin n) :=
  prob fun x ↦ i ∈ repair P u x

lemma freq_nn (P : V n → Prop) (u : V n) (i) : 0 ≤ freq P u i := prob_nn _

lemma sum_ind (T : Finset (Fin n)) :
    ∑ i, ind (i ∈ T) = (T.card : ℝ) := by
  classical
  calc
    _ = ∑ i, if i ∈ T then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ T <;> simp [h]
    _ = _ := by simp

lemma freq_sum (P : V n → Prop) (u : V n) : ∑ i, freq P u i = fair (cost P u) := by
  unfold freq prob fair
  rw [← av_sum]
  simp only [sum_ind]
  rfl

/-- Every coordinate outside the selected set has usage at most K/(h+1). -/
lemma heavy {P : V n → Prop} {u : V n} {K : ℝ} (hK : fair (cost P u) ≤ K) (h : ℕ) :
    ∃ H : Finset (Fin n), H.card ≤ h ∧ ∀ i ∉ H, freq P u i ≤ K/(h+1) := by
  let H := univ.filter fun i ↦ K/((h : ℝ)+1) < freq P u i
  refine ⟨H, ?_, fun i hi ↦ le_of_not_gt fun he ↦ hi (by simp [H, he])⟩
  by_contra! hbad
  have he : ∑ _i ∈ H, K/((h : ℝ)+1) < ∑ i ∈ H, freq P u i :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun _ hi ↦ (mem_filter.mp hi).2
  have ht := sum_le_univ_sum_of_nonneg (s := H) (freq_nn P u)
  rw [freq_sum] at ht
  rw [sum_const, nsmul_eq_mul] at he
  have hn : 0 ≤ K := le_trans (av_nn (half n) fun _ ↦ Nat.cast_nonneg _) hK
  have hc : (h : ℝ)+1 ≤ H.card := by exact_mod_cast hbad
  have ha := mul_le_mul_of_nonneg_right hc (div_nonneg hn (by positivity : 0 ≤ (h:ℝ)+1))
  rw [mul_div_cancel₀ _ (by positivity)] at ha
  exact (not_lt_of_ge hK) ((ha.trans_lt he).trans_le ht)

end P358

end

/-! A certificate must intersect every compatible repair. -/
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {b : ℝ} {up : Bool}

/-- Increasingness is only needed for the stronger observation. -/
def Allowed (up : Bool) (P : V n → Prop) : Prop :=
  up = true → ∀ x y, x ≤ y → P x → P y

def Agrees (T : Finset (Fin n)) (x y : V n) : Prop := ∀ i ∈ T, x i = y i

def Blocks (P : V n → Prop) (T : Finset (Fin n)) (x : V n) : Prop :=
  ∀ y, Agrees T x y → ¬P y

def Survives (P : V n → Prop) (S : Finset (Fin n)) (x : V n) (T : Finset (Fin n)) :=
  Disjoint T S ∧ Blocks P T x

def Winner (P : V n → Prop) (S : Finset (Fin n)) (x : V n) :=
  ∃ y, P y ∧ ∀ i, i ∉ S → x i = y i

/-- Reciprocal of the minimum length of a visible rejection certificate, zero on success. -/
def risk (P : V n → Prop) (S : Finset (Fin n)) (x : V n) : ℝ := by
  classical
  exact ((univ : Finset (Finset (Fin n))).image fun T ↦
    if Survives P S x T then (T.card : ℝ)⁻¹ else 0).max' (univ_nonempty.image _)

lemma risk_le {P : V n → Prop} {S : Finset (Fin n)} {x : V n} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ T, Survives P S x T → (T.card : ℝ)⁻¹ ≤ a) : risk P S x ≤ a := by
  classical
  apply max'_le
  intro t ht
  obtain ⟨T, _, rfl⟩ := mem_image.mp ht
  split
  · exact h T ‹_›
  · exact ha

lemma risk_lower {P : V n → Prop} {S T : Finset (Fin n)} {x : V n}
    (h : Survives P S x T) : (T.card : ℝ)⁻¹ ≤ risk P S x := by
  classical
  apply le_max'
  exact mem_image.mpr ⟨T, mem_univ _, if_pos h⟩

lemma risk_nn (P : V n → Prop) (S : Finset (Fin n)) (x : V n) : 0 ≤ risk P S x := by
  classical
  apply le_max'
  exact mem_image.mpr ⟨∅, mem_univ _, by simp⟩

lemma block_pos {P : V n → Prop} (hp : 0 < prob P) {T : Finset (Fin n)} {x : V n}
    (h : Blocks P T x) : 0 < (T.card : ℝ) := by
  obtain ⟨z,hz⟩ := contains hp
  have he : T ≠ ∅ := by
    intro ht
    exact h z (by simp [Agrees, ht]) hz
  exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)

lemma posterior_match {u x y : V n} (hw : weight (post up b u x) y ≠ 0)
    {i : Fin n} (hu : i ∉ support u) (hx : up = true → x i = false) : y i = x i := by
  by_contra hn
  have h0 : u i = false := by simpa using hu
  apply hw
  apply prod_eq_zero (mem_univ i)
  cases up <;> cases he : x i <;> cases hy : y i <;>
    simp_all [post, bit]

lemma meets {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    {u d x y : V n} {H T : Finset (Fin n)}
    (hw : weight (post up b d x) y ≠ 0)
    (ht : Survives P (support u ∪ H ∪ support d) x T) :
    ∃ i ∈ T, i ∈ repair P u y := by
  by_contra! h
  have eq (i : Fin n) (hi : i ∈ T) (hx : up = true → x i = false) :
      best P u y i = x i := by
    have hu := Finset.disjoint_left.mp ht.1 hi
    simp only [Finset.mem_union, not_or] at hu
    have he := posterior_match hw hu.2 hx
    have hu0 : u i = false := by simpa using hu.1.1
    have hr := h i hi
    simp [repair, edits, hu0] at hr
    exact hr.symm.trans he
  have he := (best_spec hp u y).1
  cases up
  · exact ht.2 _ (fun i hi ↦ (eq i hi (by simp)).symm) he
  · apply ht.2 (best P u y ⊔ x) _ (hm rfl _ _ le_sup_left he)
    intro i hi
    change x i = (best P u y i ⊔ x i)
    cases hx : x i with
    | false => rw [eq i hi (fun _ ↦ hx), hx]; rfl
    | true => cases best P u y i <;> rfl

lemma hit_mass {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    (hb : 0 ≤ b) {u d x : V n} {H T : Finset (Fin n)}
    (ht : Survives P (support u ∪ H ∪ support d) x T) :
    1 ≤ ∑ i ∈ T, score up b (fun y ↦ i ∈ repair P u y) d x := by
  unfold score
  rw [← av_sum, ← av_const (post up b d x) 1]
  apply av_mono' (fun i ↦ bit_ok up hb _ _)
  intro y hw
  obtain ⟨i,hi,hr⟩ := meets hm hp hw ht
  exact (yes hr).symm.le.trans (single_le_sum (f := fun j ↦ ind (j ∈ repair P u y))
    (fun _ _ ↦ ind_nn _) hi)

lemma risk_sq {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    (hb : 0 ≤ b) (u d x : V n) (H : Finset (Fin n)) :
    risk P (support u ∪ H ∪ support d) x ≤
      ∑ i ∈ Hᶜ, (score up b (fun y ↦ i ∈ repair P u y) d x)^2 := by
  let g (i) := score up b (fun y ↦ i ∈ repair P u y) d x
  apply risk_le (sum_nonneg fun _ _ ↦ sq_nonneg _)
  intro T ht
  have hT : T ⊆ Hᶜ := fun i hi ↦ mem_compl.mpr (fun he ↦
    Finset.disjoint_left.mp ht.1 hi (by simp [he]))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ ↦ sq_nonneg _))
  have h : 1 ≤ ∑ i ∈ T, g i := hit_mass hm hp hb ht
  have hc := sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1:ℝ)) g
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  rw [← one_div, div_le_iff₀' (block_pos hp ht.2)]
  exact le_trans (one_le_pow₀ h) hc

end P358

end

/-! A finite upper bound on the reciprocal of the shortest visible certificate. -/
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {b : ℝ} {up : Bool}

lemma prob_le (P : V n → Prop) : prob P ≤ 1 := by
  rw [← av_const (flat n (1/2)) 1]
  apply av_mono (half n)
  intro x
  unfold ind
  split <;> norm_num

lemma gain_pos (up : Bool) (hb : b ∈ Ioo (0 : ℝ) 1) : 0 < gain up b := by
  cases up
  · exact div_pos hb.1 (by linarith [hb.2])
  · exact hb.1

lemma mean_risk {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    (hb : b ∈ Ioo (0 : ℝ) 1) {u : V n} {H : Finset (Fin n)} {K v : ℝ}
    (hk : fair (cost P u) ≤ K) (hv : 0 ≤ v) (hh : ∀ i ∉ H, freq P u i ≤ v) :
    pair b (fun d x ↦ risk P (support u ∪ H ∪ support d) x) ≤ K * v^(gain up b) := by
  refine (pair_mono (Ioo_subset_Icc_self hb) fun d x ↦ risk_sq hm hp hb.1.le u d x H).trans ?_
  rw [pair_sum]
  have hsum : ∑ i ∈ Hᶜ, freq P u i ≤ K := by
    refine (sum_le_univ_sum_of_nonneg (freq_nn P u)).trans ?_
    rwa [freq_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hv _))
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  apply (expansion up hb (fun y ↦ i ∈ repair P u y)).trans
  rw [gain_eq up hb]
  change freq P u i ^ (1 + gain up b) ≤ freq P u i * _
  have hn := freq_nn P u i
  have hg := gain_pos up hb
  by_cases hz : freq P u i = 0
  · simp [hz, Real.zero_rpow (by positivity : 1 + gain up b ≠ 0)]
  rw [Real.rpow_add (lt_of_le_of_ne hn (Ne.symm hz)), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn (hh i (mem_compl.mp hi)) hg.le) hn

/-- Finite inequality (1) of the note, in both observation models. -/
theorem finite_estimate {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    (hn : 0 < n) {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (h : ℕ) (hr : 0 ≤ r) (hd : 0 < mass n b r) :
    ∃ S : Finset (Fin n), (S.card : ℝ) ≤ 2*s*n + h + r ∧
      fair (risk P S) ≤ budget P s * (min 1 (budget P s/(h+1)))^(gain up b) / mass n b r := by
  obtain ⟨u, hu, hk⟩ := preliminary P hs hp hn
  obtain ⟨H, hH, he⟩ := heavy hk h
  have hkn : 0 ≤ budget P s := le_trans (av_nn (half n) fun _ ↦ Nat.cast_nonneg _) hk
  have hv : 0 ≤ min 1 (budget P s/(h+1)) := by positivity
  have hm' := mean_risk hm hp hb (H := H) hk hv (fun i hi ↦ le_min (prob_le _) (he i hi))
  obtain ⟨d,hd',e⟩ := select_mask (Ioo_subset_Icc_self hb) hr
    (fun d : V n ↦ fair (risk P (support u ∪ H ∪ support d)))
    (fun _ ↦ av_nn (half n) (risk_nn _ _))
  refine ⟨support u ∪ H ∪ support d, ?_, (le_div_iff₀' hd).mpr (e.trans hm')⟩
  have hc : (support u ∪ H ∪ support d).card ≤ (support u).card + H.card + (support d).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at hc'
  linarith only [hc', hu, (Nat.cast_le (α := ℝ)).mpr hH, hd']

end P358

end

/-! Counting minimal rejection certificates. Coordinates outside the certificate are
canonically filled with false, so no partial assignment is counted twice. -/
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}

abbrev Pattern (n : ℕ) := Finset (Fin n) × V n

def canon (T : Finset (Fin n)) (x : V n) : V n :=
  fun i ↦ if i ∈ T then x i else false

def certs (P : V n → Prop) : Finset (Pattern n) := by
  classical
  exact univ.filter fun p ↦ canon p.1 p.2 = p.2 ∧ Blocks P p.1 p.2 ∧
    ∀ U, U ⊂ p.1 → ¬ Blocks P U p.2

lemma minimal_cert {P : V n → Prop} {S : Finset (Fin n)} {x : V n} (hw : ¬ Winner P S x) :
    ∃ p ∈ certs P, Survives P S x p.1 ∧ Agrees p.1 x p.2 := by
  classical
  have he : Survives P S x Sᶜ := by
    refine ⟨disjoint_compl_left, fun y hy h ↦ hw ⟨y,h,fun i hi ↦ hy i (mem_compl.mpr hi)⟩⟩
  let L := univ.filter (Survives P S x)
  obtain ⟨T, ht, hm⟩ := exists_min_image L Finset.card ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have h := (mem_filter.mp ht).2
  have ha : Agrees T x (canon T x) := fun i hi ↦ by simp [canon,hi]
  refine ⟨(T,canon T x), ?_, h, ha⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_, ?_, ?_⟩
  · funext i
    simp [canon]
  · exact fun y hy ↦ h.2 y (fun i hi ↦ (ha i hi).trans (hy i hi))
  · intro U hu hu'
    have hU : Survives P S x U :=
      ⟨Disjoint.mono_left hu.1 h.1, fun y hy ↦
        hu' y (fun i hi ↦ (ha i (hu.1 hi)).symm.trans (hy i hi))⟩
    exact (not_lt_of_ge (hm U (mem_filter.mpr ⟨mem_univ _, hU⟩))) (card_lt_card hu)

lemma matching (T : Finset (Fin n)) (z : V n) :
    prob (fun x ↦ Agrees T x z) = (1/2 : ℝ)^T.card := by
  classical
  let g (i : Fin n) (y : Bool) := if i ∈ T then ind (y = z i) else 1
  have e (x : V n) : ind (Agrees T x z) = ∏ i, g i (x i) := by
    by_cases h : Agrees T x z
    · rw [yes h]
      symm
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ T
      · simp [g, hi, h i hi]
      · simp [g, hi]
    · rw [no h]
      unfold Agrees at h
      push Not at h
      obtain ⟨i,hi,he⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [g, hi, he])).symm
  have hw (x : V n) : weight (flat n (1/2)) x = ∏ _i : Fin n, (1/2 : ℝ) := by
    apply prod_congr rfl
    intro i _
    cases h : x i <;> norm_num [flat, h]
  have eg (i : Fin n) : (∑ y : Bool, 1/2 * g i y) = if i ∈ T then (1/2 : ℝ) else 1 := by
    by_cases hi : i ∈ T <;> cases hz : z i <;> norm_num [Fintype.sum_bool, g, hi, hz, ind]
  unfold prob fair av
  simp only [e, hw, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (y : Bool) ↦ 1/2 * g i y)]
  simp only [eg, Fintype.prod_ite_mem, prod_const]

def longMatch (w : ℕ) (p : Pattern n) (x : V n) := w < p.1.card ∧ Agrees p.1 x p.2

lemma long_prob (w : ℕ) (p : Pattern n) :
    prob (longMatch w p) ≤ (1/2 : ℝ)^(w+1) := by
  by_cases h : w < p.1.card
  · unfold longMatch
    simp only [h, true_and, matching]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  · simp [prob, fair, longMatch, h]

lemma rejection_point {P : V n → Prop} (hp : 0 < prob P) (S : Finset (Fin n)) (w : ℕ)
    (x : V n) :
    ind (¬ Winner P S x) ≤ w * risk P S x + ∑ p ∈ certs P, ind (longMatch w p x) := by
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (risk_nn P S x)
  have h1 : 0 ≤ ∑ p ∈ certs P, ind (longMatch w p x) := sum_nonneg fun _ _ ↦ ind_nn _
  by_cases hw : Winner P S x
  · rw [no (not_not.mpr hw)]
    exact add_nonneg h0 h1
  rw [yes hw]
  obtain ⟨p,hp',ht,ha⟩ := minimal_cert hw
  rcases le_or_gt p.1.card w with he|he
  · have h := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr he) (risk_lower ht)
      (by positivity) (by positivity)
    rw [mul_inv_cancel₀ (block_pos hp ht.2).ne'] at h
    exact h.trans (le_add_of_nonneg_right h1)
  · have h : longMatch w p x := ⟨he,ha⟩
    apply le_add_of_nonneg_left h0 |>.trans'
    exact (yes h).symm.le.trans (single_le_sum (f := fun q ↦ ind (longMatch w q x))
      (fun _ _ ↦ ind_nn _) hp')

lemma prob_not (P : V n → Prop) : prob (fun x ↦ ¬ P x) = 1 - prob P := by
  have h (x) : ind (¬ P x) + ind (P x) = 1 := by
    by_cases hx : P x <;> simp [hx]
  apply eq_sub_iff_add_eq.mpr
  unfold prob fair
  rw [← av_add]
  simp only [h, av_const]

/-- Inequality (3). The coalition is the same at every cutoff. -/
theorem rejection {P : V n → Prop} (hp : 0 < prob P) (S : Finset (Fin n)) (w : ℕ) :
    1 - prob (Winner P S) ≤ (w : ℝ) * fair (risk P S) +
      (certs P).card * (1/2 : ℝ)^(w+1) := by
  rw [← prob_not]
  refine (av_mono (half n) (rejection_point hp S w)).trans ?_
  rw [av_add, av_mul, av_sum]
  apply add_le_add (le_refl _)
  have h := sum_le_sum (s := certs P) (fun p _ ↦ long_prob w p)
  rw [sum_const, nsmul_eq_mul] at h
  exact h

end P358

end

/-! Mask-size concentration and the long-certificate tail. -/
noncomputable section
namespace P358
open Real Finset

lemma mask_second (n : ℕ) (b : ℝ) :
    av (flat n b) (fun u ↦ ((support u).card : ℝ)^2) =
      (b*n)^2 + b*(1-b)*n := by
  induction n with
  | zero => simp [av_zero, support]
  | succ n ih =>
    have e (i : Bool) (x : V n) : ((support (Fin.cons i x)).card : ℝ) =
        (if i then 1 else 0) + (support x).card := by
      simp only [support, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      push_cast
      split <;> rfl
    have d (r : ℝ) : (1+r)^2 = 1+2*r+r^2 := by ring
    rw [av_succ, show flat (n+1) b ∘ Fin.succ = flat n b from rfl]
    simp only [e, Bool.false_eq_true, if_false, if_true, zero_add, d, av_add, av_const,
      av_mul, av_size, ih]
    unfold flat
    push_cast
    ring

lemma mask_variance (n : ℕ) (b : ℝ) :
    av (flat n b) (fun u ↦ (((support u).card : ℝ)-b*n)^2) = b*(1-b)*n := by
  have e (r : ℝ) : (r-b*n)^2 = r^2+(-2*b*n)*r+(b*n)^2 := by ring
  simp only [e, av_add, av_mul, av_size, mask_second, av_const]
  ring

lemma mask_half {n : ℕ} (hn : 0 < n) {b r : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hr : b*n ≤ r) (ht : (n : ℝ) ≤ (r-b*n)^2) : 1/2 ≤ mass n b r := by
  have hx (u : V n) : (n : ℝ) ≤ (n : ℝ)*ind ((support u).card ≤ r) +
      (((support u).card : ℝ)-b*n)^2 := by
    by_cases h : ((support u).card : ℝ) ≤ r
    · rw [yes h, mul_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [no h, mul_zero, zero_add]
      apply ht.trans
      exact sq_le_sq' (by linarith) (by linarith)
  have he := av_mono (valid_flat hb) hx
  rw [av_const, av_add, av_mul, mask_variance] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  unfold mass
  linarith only [he, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (b - 1/2)),
    Nat.cast_nonneg (α := ℝ) n]

def cutoff (n m : ℕ) : ℕ := ⌈(log (m+1) + log n) / log 2⌉₊

lemma long_tail (n m : ℕ) (hn : 0 < n) :
    (m : ℝ) * (1/2:ℝ)^(cutoff n m+1) ≤ (n : ℝ)⁻¹ := by
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have he : log (m+1) + log n ≤ (cutoff n m : ℝ) * log 2 :=
    (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hc : log (((m:ℝ)+1)*n) ≤ log ((2:ℝ)^(cutoff n m+1)) := by
    rw [log_mul (by positivity) (by positivity), log_pow]
    push_cast
    linarith
  have hh := (Real.log_le_log_iff (by positivity) (by positivity)).mp hc
  rw [div_pow, one_pow, mul_one_div, ← one_div (n:ℝ), div_le_div_iff₀ (by positivity)
    (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

end P358

end

/-! Quantitative estimates for a fixed coalition fraction. -/
noncomputable section
namespace P358
open Real Set
variable {n : ℕ} {a b t β : ℝ} {up : Bool}

lemma gap (m : Bool) (ha : a ∈ Ioo (0:ℝ) 1) (_hb : b ∈ Ioo (0:ℝ) 1) (hle : b ≤ a) :
    0 ≤ gain m a - gain m b ∧ gain m a - gain m b ≤ 2*(a-b) := by
  cases m
  · have h1 : 1 < 2-a := by linarith [ha.2]
    have h2 : 1 < 2-b := by linarith
    have h3 : 1 ≤ (2-a)*(2-b) := one_le_mul_of_one_le_of_one_le h1.le h2.le
    have e : gain false a - gain false b = 2*(a-b)/((2-a)*(2-b)) := by
      have ha' : 0 < 2-a := by linarith
      have hb' : 0 < 2-b := by linarith
      simp only [gain, Bool.false_eq_true, if_false]
      field_simp
      ring
    rw [e]
    have he := sub_nonneg.mpr hle
    exact ⟨div_nonneg (by positivity) (by linarith), div_le_self (by positivity) h3⟩
  · simp only [gain, if_true]
    constructor <;> linarith

def rate (g : ℝ) (n : ℕ) := (log n)^(2+3*g) / (n:ℝ)^g
def factor (β g : ℝ) := 2*(β+1)*((β+1)^g)*exp 10

lemma power_loss (m : Bool) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ht : 1 < log n) (he : b = a - 5 / log n) (hn : 0 < n) :
    (n:ℝ)^(gain m a) ≤ exp 10 * (n:ℝ)^(gain m b) := by
  have hn0 : 0 < (n:ℝ) := by positivity
  have hlog : 0 < log n := by linarith
  have hba : b ≤ a := by rw [he]; exact sub_le_self _ (by positivity)
  have h := mul_le_mul_of_nonneg_left (gap m ha hb hba).2 hlog.le
  rw [← div_le_iff₀ (by positivity : 0 < (n:ℝ)^(gain m b)), ← Real.rpow_sub hn0,
      Real.rpow_def_of_pos hn0, exp_le_exp]
  apply h.trans
  rw [he]
  field_simp
  linarith

lemma scale_bound (m : Bool) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ht : 1 < log n) (he : b = a - 5 / log n) (hn : 0 < n) (hβ : 0 < β)
    {K d : ℝ} (hk0 : 0 ≤ K) (hk : K ≤ (β+1)*(log n)^2)
    (hd : 1/2 ≤ d) {h : ℕ} (hh : (n:ℝ) / log n ≤ (h:ℝ)+1) :
    K * (min 1 (K/((h:ℝ)+1)))^(gain m b) / d ≤ factor β (gain m a)*rate (gain m a) n := by
  have hn0 : 0 < (n:ℝ) := by positivity
  have hlog : 0 < log n := by linarith
  have hba : b ≤ a := by rw [he]; exact sub_le_self _ (by positivity)
  have hga := gain_pos m ha
  have hgb := gain_pos m hb
  have hg := sub_nonneg.mp (gap m ha hb hba).1
  have hden : 0 < d := by linarith
  have hv : min 1 (K/((h:ℝ)+1)) ≤ (β+1)*(log n)^3/n := by
    refine (min_le_right _ _).trans ?_
    apply le_trans (b := (β+1)*(log n)^2 / ((n:ℝ)/log n))
    · exact div_le_div₀ (by positivity) hk (by positivity) hh
    · apply le_of_eq
      field_simp
  have hm : 1 ≤ (β+1)*(log n)^3 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ht.le)
  have hp : (min 1 (K/((h:ℝ)+1)))^(gain m b) ≤
      ((β+1)*(log n)^3)^(gain m a) * (exp 10 / (n:ℝ)^(gain m a)) := by
    apply (Real.rpow_le_rpow (by positivity) hv hgb.le).trans
    rw [Real.div_rpow (by positivity) hn0.le, div_eq_mul_one_div]
    apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hm hg) _ (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact power_loss m ha hb ht he hn
  calc
    _ ≤ (β+1)*(log n)^2 * (((β+1)*(log n)^3)^(gain m a) *
        (exp 10 / (n:ℝ)^(gain m a))) / (1/2) := by
      exact div_le_div₀ (by positivity) (mul_le_mul hk hp (by positivity) (by positivity))
        (by norm_num) hd
    _ = _ := by
      unfold factor rate
      rw [Real.mul_rpow (by positivity) (by positivity : 0 ≤ (log n)^3),
        ← Real.rpow_natCast_mul hlog.le, Real.rpow_add hlog 2 (3*gain m a),
        Real.rpow_two]
      norm_num
      ring

end P358

end

/-! A coalition of the prescribed fraction with an explicit error bound. -/
noncomputable section
namespace P358
open Real Set
variable {n : ℕ} {a β : ℝ} {up : Bool}

def err (β g : ℝ) (n m : ℕ) :=
  (cutoff n m : ℝ) * (factor β g * rate g n) + (n:ℝ)⁻¹

/-- Uniform in the rule. Only the lower density bound and the number of certificates enter. -/
theorem quantitative {P : V n → Prop} (hm : Allowed up P) (ha : a ∈ Ioo (0:ℝ) 1)
    (hβ : 0 < β) (hn : 0 < n) (ht : 1 < log n) (ha' : 5/a < log n)
    (ht' : log n ^ 2 ≤ n) (hp : (n:ℝ)^(-β) ≤ prob P) :
    ∃ S : Finset (Fin n), (S.card : ℝ) ≤ a*n ∧
      1 - prob (Winner P S) ≤ err β (gain up a) n (certs P).card := by
  let s := 1/log n
  let b := a-5/log n
  let r := b*n + (n:ℝ)/log n
  let h := ⌊(n:ℝ)/log n⌋₊
  have hn0 : 0 < (n:ℝ) := by positivity
  have ht0 : 0 < log n := by linarith
  have hs : s ∈ Ioo (0:ℝ) 1 := ⟨by unfold s; positivity, (div_lt_one ht0).mpr ht⟩
  have hb : b ∈ Ioo (0:ℝ) 1 := by
    have h1 := (div_lt_iff₀ ha.1).mp ha'
    exact ⟨sub_pos.mpr ((div_lt_iff₀ ht0).mpr (by linarith)),
      (sub_le_self _ (by positivity)).trans_lt ha.2⟩
  have hr : b*n ≤ r := le_add_of_nonneg_right (by positivity)
  have hr0 : 0 ≤ r := le_trans (mul_nonneg hb.1.le hn0.le) hr
  have hd : 1/2 ≤ mass n b r := by
    apply mask_half hn (Ioo_subset_Icc_self hb) hr
    rw [show r-b*n = (n:ℝ)/log n by unfold r; ring, div_pow]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ht' hn0.le]
  have hp0 : 0 < prob P := lt_of_lt_of_le (by positivity) hp
  obtain ⟨S,hS,hR⟩ := finite_estimate hm hp0 hn hs hb h hr0 (by linarith)
  refine ⟨S,hS.trans ?_, ?_⟩
  · have hh : (h:ℝ) ≤ (n:ℝ)/log n := Nat.floor_le (by positivity)
    unfold s r b
    have hh' : 0 ≤ (n:ℝ)/log n := by positivity
    simp only [div_eq_mul_inv] at hh hh' ⊢
    linarith only [hh, hh']
  have hk : budget P s ≤ (β+1)*(log n)^2 := by
    have hlog := Real.log_le_log (by positivity) hp
    rw [Real.log_rpow hn0] at hlog
    unfold budget s
    rw [show 2*(1/log n) = 2/log n by ring, div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hlog ht0.le, sq_nonneg (log n),
      mul_nonneg hβ.le (sq_nonneg (log n))]
  have hk0 : 0 ≤ budget P s :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp0.le (prob_le _)))
      (mul_nonneg zero_le_two hs.1.le)
  have e := hR.trans (scale_bound up ha hb ht rfl hn hβ hk0 hk hd
    (h := h) (Nat.lt_floor_add_one _).le)
  exact (rejection hp0 S (cutoff n (certs P).card)).trans
    (add_le_add (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)) (long_tail _ _ hn))

end P358

end

/-! The exact logarithmic rate in the certificate count hypothesis. -/
noncomputable section
namespace P358
open Real Filter
open scoped Topology Asymptotics

/-- This is log(m+1) = o(n^g / log(n)^(2+3g)), written as a limit of a product. -/
def Few (g : ℝ) (m : ℕ → ℕ) :=
  Tendsto (fun n ↦ log ((m n:ℝ)+1) * rate g n) atTop (𝓝 0)

lemma log_power_small (r : ℝ) {g : ℝ} (hg : 0 < g) :
    Tendsto (fun n : ℕ ↦ log n ^ r / (n:ℝ)^g) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop r hg).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

lemma eventually_log : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma large_n : ∀ᶠ n : ℕ in atTop, log n ^ 2 ≤ (n:ℝ) := by
  filter_upwards [(log_power_small 2 (show (0:ℝ) < 1 by norm_num)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), eventually_gt_atTop 0] with n he hn
  rw [Real.rpow_two, Real.rpow_one] at he
  exact ((div_lt_one (by positivity : 0 < (n:ℝ))).mp he).le

lemma log_rate {g : ℝ} (hg : 0 < g) :
    Tendsto (fun n : ℕ ↦ log n * rate g n) atTop (𝓝 0) := by
  apply (log_power_small (1+(2+3*g)) hg).congr'
  filter_upwards [eventually_log.eventually (eventually_gt_atTop 0)] with n hn
  dsimp [rate]
  rw [Real.rpow_add hn, Real.rpow_one]
  ring

lemma cutoff_rate {g : ℝ} (hg : 0 < g) {m : ℕ → ℕ} (hm : Few g m) :
    Tendsto (fun n ↦ (cutoff n (m n) : ℝ) * rate g n) atTop (𝓝 0) := by
  have hr : Tendsto (rate g) atTop (𝓝 0) := log_power_small (2+3*g) hg
  have ht := ((hm.add (log_rate hg)).div_const (log 2)).add hr
  simp only [zero_add, zero_div] at ht
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_log.eventually (eventually_gt_atTop 0)] with n hn
    dsimp [rate] at *
    positivity
  · filter_upwards [eventually_log.eventually (eventually_gt_atTop 0)] with n hn
    have hh : 0 ≤ log ((m n:ℝ)+1) := log_nonneg (by simp)
    have hc := Nat.ceil_lt_add_one (div_nonneg (add_nonneg hh hn.le) h2.le)
    have h : 0 ≤ rate g n := by unfold rate; positivity
    apply le_trans (mul_le_mul_of_nonneg_right hc.le h)
    apply le_of_eq
    ring

lemma err_limit (β : ℝ) {g : ℝ} (hg : 0 < g) {m : ℕ → ℕ} (hm : Few g m) :
    Tendsto (fun n ↦ err β g n (m n)) atTop (𝓝 0) := by
  have ht := ((cutoff_rate hg hm).const_mul (factor β g)).add
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [mul_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [err, Pi.inv_apply]
  ring

/-- Any strictly smaller power in the exponent suffices. -/
lemma few_of_exp {g d : ℝ} (hd : d < g) (hg : 0 < g) {m : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, (m n:ℝ) ≤ exp ((n:ℝ)^d)) : Few g m := by
  have hr : Tendsto (rate g) atTop (𝓝 0) := log_power_small _ hg
  have ht := (hr.const_mul (log 2)).add (log_power_small (2+3*g) (sub_pos.mpr hd))
  rw [mul_zero, zero_add] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_log.eventually (eventually_gt_atTop 0)] with n hn
    have : 0 ≤ log ((m n:ℝ)+1) := log_nonneg (by simp)
    unfold rate
    positivity
  · filter_upwards [hm, eventually_gt_atTop 0,
      eventually_log.eventually (eventually_gt_atTop 0)] with n hn hn' hlog
    have hnc : 0 < (n:ℝ) := by positivity
    have he := Real.one_le_exp (Real.rpow_nonneg hnc.le d)
    have hc := log_le_log (by positivity : 0 < (m n:ℝ)+1)
      (show (m n:ℝ)+1 ≤ 2*exp ((n:ℝ)^d) by linarith)
    rw [log_mul (by norm_num) (by positivity), log_exp] at hc
    have h : 0 ≤ rate g n := by unfold rate; positivity
    apply le_trans (mul_le_mul_of_nonneg_right hc h)
    unfold rate
    rw [Real.rpow_sub hnc]
    exact le_of_eq (by field_simp)

end P358

end

/-! The certificate obstruction in the original P358 notation. -/
noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
open scoped Topology

abbrev Rule (n : ℕ) := V n → Bool

def accepts {n : ℕ} (f : Rule n) (x : V n) : Prop := f x = true

def count {n : ℕ} (f : Rule n) := (certs (accepts f)).card

lemma prob_accepts {n : ℕ} (f : Rule n) : prob (accepts f) = expectation f := fair_ind _

lemma winner_iff {n : ℕ} (f : Rule n) (S : Finset (Fin n)) :
    prob (Winner (accepts f) S) = expectation f + Iplus f S := by
  rw [prob, fair_ind, Iplus]
  unfold Winner accepts
  ring

lemma pad {n : ℕ} {S T : Finset (Fin n)} (h : S ⊆ T) (P : V n → Prop) :
    prob (Winner P S) ≤ prob (Winner P T) := by
  apply av_mono (half n)
  intro x
  by_cases hw : Winner P S x
  · have ht : Winner P T x := by
      obtain ⟨y,hy,he⟩ := hw
      exact ⟨y,hy, fun i hi ↦ he i (fun hi' ↦ hi (h hi'))⟩
    rw [yes hw, yes ht]
  · rw [no hw]
    exact ind_nn _

/-- For any fixed fraction, success tends to one under the certificate condition.
The coalition is existentially quantified outside the probability over votes. -/
theorem influential {a β : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hβ : 0 < β)
    {up : Bool} (f : ∀ n, Rule n) (hm : ∀ᶠ n : ℕ in atTop, Allowed up (accepts (f n)))
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ expectation (f n))
    (hf : Few (gain up a) (fun n ↦ count (f n))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n), (S.card:ℝ) ≤ a*n ∧
      1-ε < expectation (f n) + Iplus (f n) S := by
  have he := (err_limit β (gain_pos up ha) hf).eventually (gt_mem_nhds hε)
  filter_upwards [hm, hp, he, large_n, eventually_gt_atTop 0,
    eventually_log.eventually (eventually_gt_atTop 1),
    eventually_log.eventually (eventually_gt_atTop (5/a))] with n hn hd hc ht hn' h1 h2
  rw [← prob_accepts] at hd
  obtain ⟨S,hs,hwin⟩ := quantitative hn ha hβ hn' h1 h2 ht hd
  refine ⟨S,hs,?_⟩
  rw [← winner_iff]
  have h := hwin.trans_lt hc
  linarith

/-- The floor convention and influence match the question on page 3 exactly. -/
theorem tenth {β : ℝ} (hβ : 0 < β) {up : Bool} (f : ∀ n, Rule n)
    (hm : ∀ᶠ n : ℕ in atTop, Allowed up (accepts (f n)))
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ expectation (f n) ∧ expectation (f n) ≤ 1/2)
    (hf : Few (gain up (1/10)) (fun n ↦ count (f n))) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n), S.card = n/10 ∧ 1/4 < Iplus (f n) S := by
  have h := influential (show 1/10 ∈ Set.Ioo (0:ℝ) 1 by constructor <;> norm_num) hβ f hm
    (hp.mono fun _ h ↦ h.1) hf (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [h,hp] with n hh hn
  obtain ⟨S,hs,he⟩ := hh
  have hsize : S.card ≤ n / 10 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr
    exact_mod_cast (show (S.card:ℝ)*10 ≤ n by linarith)
  obtain ⟨T,ht,_,hc⟩ := exists_subsuperset_card_eq (subset_univ S) hsize
    (by simpa using Nat.div_le_self n 10)
  refine ⟨T,hc,?_⟩
  have hmono := pad ht (accepts (f n))
  rw [winner_iff, winner_iff] at hmono
  linarith [hn.2]

theorem arbitrary_rules {β : ℝ} (hβ : 0 < β) (f : ∀ n, Rule n)
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ expectation (f n) ∧ expectation (f n) ≤ 1/2)
    (hf : ∀ᶠ n : ℕ in atTop, (count (f n):ℝ) ≤ exp ((n:ℝ)^(0.052:ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n), S.card = n/10 ∧ 1/4 < Iplus (f n) S := by
  apply tenth hβ (up := false) f (Eventually.of_forall fun _ h ↦ by cases h) hp
  exact few_of_exp (by norm_num [gain] : (0.052 : ℝ) < gain false (1/10))
    (by norm_num [gain]) hf

theorem increasing_rules {β : ℝ} (hβ : 0 < β) (f : ∀ n, Rule n)
    (hm : ∀ᶠ n : ℕ in atTop, Monotone (f n))
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ expectation (f n) ∧ expectation (f n) ≤ 1/2)
    (hf : ∀ᶠ n : ℕ in atTop, (count (f n):ℝ) ≤ exp ((n:ℝ)^(0.099:ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n), S.card = n/10 ∧ 1/4 < Iplus (f n) S := by
  apply tenth hβ (up := true) f _ hp
  · exact few_of_exp (by norm_num [gain] : (0.099 : ℝ) < gain true (1/10))
      (by norm_num [gain]) hf
  · filter_upwards [hm] with n hn
    intro _ x y hxy h
    have e := hn hxy
    unfold accepts at *
    rw [h] at e
    exact Bool.eq_true_of_true_le e

end P358

end

/-! A direct statement for clause lists. -/
noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
variable {n : ℕ}

def PositiveCNF (f : Rule n) (C : Finset (Finset (Fin n))) : Prop :=
  ∀ x, f x = true ↔ ∀ E ∈ C, ∃ i ∈ E, x i = true

lemma PositiveCNF.mono {f : Rule n} {C} (h : PositiveCNF f C) : Monotone f := by
  intro x y he
  cases hx : f x with
  | false => cases f y <;> decide
  | true =>
    have hy : f y = true := by
      apply (h y).mpr
      intro E hE
      obtain ⟨i,hi,hx'⟩ := (h x).mp hx E hE
      exact ⟨i,hi,Bool.eq_true_of_true_le (hx' ▸ he i)⟩
    rw [hy]

lemma PositiveCNF.card {f : Rule n} {C} (h : PositiveCNF f C) : count f ≤ C.card := by
  classical
  let code : Finset (Fin n) → Pattern n := fun E ↦ (E,fun _ ↦ false)
  suffices hh : certs (accepts f) ⊆ C.image code from
    (Finset.card_le_card hh).trans (Finset.card_image_le)
  rintro ⟨T,x⟩ hp
  unfold certs at hp
  obtain ⟨_,hc,hb,hm⟩ := mem_filter.mp hp
  let y (i : Fin n) := if i ∈ T then x i else true
  have he : ¬ f y = true := hb y (by intro i hi; simp [y,hi])
  rw [h] at he
  push Not at he
  obtain ⟨E,hE,h0⟩ := he
  have ht : E ⊆ T := by
    intro i hi
    by_contra hn
    have := h0 i hi
    simp [y,hn] at this
  have hx (i) (hi : i ∈ E) : x i = false := by
    simpa [y, ht hi] using h0 i hi
  have hblock : Blocks (accepts f) E x := by
    intro z hz h'
    obtain ⟨i,hi,hi'⟩ := (h z).mp h' E hE
    have eq := hz i hi
    simp [hi',hx i hi] at eq
  have het : E = T := by
    by_contra hn
    exact hm E (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hn⟩) hblock
  subst E
  refine mem_image.mpr ⟨T,hE,?_⟩
  have hh : x = fun _ ↦ false := by
    funext i
    by_cases hi : i ∈ T
    · exact hx _ hi
    · have heq : canon T x i = x i := congrFun hc i
      simpa [canon,hi] using heq.symm
  rw [hh]

/-- Polynomially dense positive CNFs with at most exp(n^0.099) groups are excluded. -/
theorem clause_lists {β : ℝ} (hβ : 0 < β) (f : ∀ n, Rule n)
    (C : ∀ n, Finset (Finset (Fin n)))
    (hm : ∀ᶠ n : ℕ in atTop, PositiveCNF (f n) (C n))
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ expectation (f n) ∧ expectation (f n) ≤ 1/2)
    (hf : ∀ᶠ n : ℕ in atTop, ((C n).card:ℝ) ≤ exp ((n:ℝ)^(0.099:ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n), S.card = n/10 ∧ 1/4 < Iplus (f n) S := by
  apply increasing_rules hβ f (hm.mono fun _ h ↦ h.mono) hp
  filter_upwards [hm,hf] with n h hn
  exact (Nat.cast_le.mpr h.card).trans hn

end P358

end
