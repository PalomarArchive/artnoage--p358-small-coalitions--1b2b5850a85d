module

public import P358Proof.RateSharp

@[expose] public section


/-!
# Fair-cube Log-Sobolev and Falik–Samorodnitsky inequalities (`RateAnalyticLogSobolev.lean`)

Provides a self-contained elementary proof on the uniform Boolean cube `{0,1}^n` of:

1. `two_point_log_sobolev`: the sharp two-point logarithmic Sobolev inequality
   `((a^2 log(a^2) + b^2 log(b^2))/2 - ((a^2+b^2)/2) log((a^2+b^2)/2)) ≤ (a - b)^2 / 2`
   for `a, b ≥ 0`, via direct second-derivative monotonicity on `[0, 1)`.
2. `cube_log_sobolev`: Gross's logarithmic Sobolev inequality
   `ent (f^2) ≤ (1 / 2) * ∑ i, E[(D_i f)^2]`
   for every real function `f : V n → ℝ`, by induction on `n` and Cauchy–Schwarz.
3. `falik_samorodnitsky`: the sharp Falik–Samorodnitsky inequality
   `2 * Var(f) * (2 + log (4 * Var(f) / ∑ i, (E[|D_i f|])^2)) ≤ ∑ i, E[(D_i f)^2]`
   via an inductive martingale decomposition (requiring no Fourier machinery),
   Jensen's inequality for `ent (g^2)`, and the log-sum inequality.
4. `falik_samorodnitsky_gainSum`: specialization to monotone Boolean predicates in
   the `gainSum` normalization of `RateSharp`.
-/

noncomputable section
namespace P358.Rate
open Real Finset
open P358.Reduction

/-! ## Basic functionals on the fair Boolean cube -/

/-- The entropy kernel `t ↦ t * log t` (with `0 * log 0 = 0`). -/
def xlogx (t : ℝ) : ℝ := t * log t

@[simp] lemma xlogx_zero : xlogx 0 = 0 := by simp [xlogx]

lemma xlogx_mul {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    xlogx (c * u) = c * xlogx u + c * u * log c := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp [xlogx]
  · unfold xlogx
    rw [log_mul hc.ne' hu'.ne']
    ring

/-- Entropy functional `Ent(f) = E[f log f] - E[f] log E[f]` on the fair cube. -/
def ent {n : ℕ} (f : V n → ℝ) : ℝ :=
  fair (fun x ↦ xlogx (f x)) - xlogx (fair f)

/-- Variance `Var(f) = E[f^2] - (E[f])^2` on the fair cube. -/
def variance {n : ℕ} (f : V n → ℝ) : ℝ :=
  fair (fun x ↦ f x ^ 2) - fair f ^ 2

/-- Discrete partial derivative along coordinate `i`. -/
def derivAt {n : ℕ} (i : Fin n) (f : V n → ℝ) (x : V n) : ℝ :=
  f (writeBit i true x) - f (writeBit i false x)

/-- Total Dirichlet energy `∑ i, E[(D_i f)^2]`. -/
def dirichlet {n : ℕ} (f : V n → ℝ) : ℝ :=
  ∑ i : Fin n, fair (fun x ↦ derivAt i f x ^ 2)

/-- L¹ norm `E[|D_i f|]` of the `i`-th discrete partial derivative. -/
def absDerivMean {n : ℕ} (i : Fin n) (f : V n → ℝ) : ℝ :=
  fair (fun x ↦ |derivAt i f x|)

/-! ## Elementary fair-expectation utilities -/

lemma fair_nn {n : ℕ} {f : V n → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ fair f :=
  av_nn (half n) h

lemma fair_mono {n : ℕ} {f g : V n → ℝ} (h : ∀ x, f x ≤ g x) : fair f ≤ fair g :=
  av_mono (half n) h

lemma fair_add {n : ℕ} (f g : V n → ℝ) :
    fair (fun x ↦ f x + g x) = fair f + fair g :=
  av_add _ f g

lemma fair_mul {n : ℕ} (c : ℝ) (f : V n → ℝ) :
    fair (fun x ↦ c * f x) = c * fair f :=
  av_mul _ c f

lemma fair_sub {n : ℕ} (f g : V n → ℝ) :
    fair (fun x ↦ f x - g x) = fair f - fair g := by
  have he : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := by
    funext x; ring
  rw [he, fair_add, fair_mul]
  ring

@[simp] lemma fair_const {n : ℕ} (c : ℝ) : fair (fun _ : V n ↦ c) = c :=
  av_const _ c

lemma fair_zero_dim (f : V 0 → ℝ) : fair f = f Fin.elim0 :=
  av_zero _ f

lemma fair_weight_pos {n : ℕ} (x : V n) : 0 < weight (flat n (1 / 2)) x := by
  apply prod_pos
  intro i _
  unfold flat
  split <;> norm_num

lemma fair_pos_of_nonneg_exists {n : ℕ} {f : V n → ℝ} (hnn : ∀ x, 0 ≤ f x)
    {x₀ : V n} (hx₀ : 0 < f x₀) : 0 < fair f := by
  unfold fair av
  refine sum_pos' (fun x _ ↦ mul_nonneg (wt_nn (half n) x) (hnn x)) ?_
  exact ⟨x₀, mem_univ x₀, mul_pos (fair_weight_pos x₀) hx₀⟩

lemma fair_eq_zero_iff_nonneg {n : ℕ} {f : V n → ℝ} (hnn : ∀ x, 0 ≤ f x) :
    fair f = 0 ↔ ∀ x, f x = 0 := by
  constructor
  · intro h0 x
    by_contra hne
    have hpos : 0 < f x := lt_of_le_of_ne (hnn x) (Ne.symm hne)
    exact (fair_pos_of_nonneg_exists hnn hpos).ne' h0
  · intro h
    simp [fair, av, h]

lemma abs_fair_le {n : ℕ} (f : V n → ℝ) :
    |fair f| ≤ fair (fun x ↦ |f x|) := by
  rw [abs_le]
  constructor
  · have h : fair (fun x ↦ -|f x|) ≤ fair f :=
      fair_mono fun x ↦ neg_abs_le (f x)
    have hneg : fair (fun x ↦ -|f x|) = -fair (fun x ↦ |f x|) := by
      simpa using fair_mul (-1) (fun x ↦ |f x|)
    linarith
  · exact fair_mono fun x ↦ le_abs_self (f x)

lemma fair_cauchy_schwarz {n : ℕ} (f g : V n → ℝ) :
    fair (fun x ↦ f x * g x) ^ 2 ≤
      fair (fun x ↦ f x ^ 2) * fair (fun x ↦ g x ^ 2) := by
  let a := fair (fun x ↦ f x ^ 2)
  let c := fair (fun x ↦ g x ^ 2)
  let d := fair (fun x ↦ f x * g x)
  have hq (t : ℝ) : 0 ≤ a * (t * t) + 2 * d * t + c := by
    have h := fair_nn (n := n) (f := fun x ↦
        (t * t) * f x ^ 2 + (2 * t) * (f x * g x) + g x ^ 2) fun x ↦ by
      nlinarith only [sq_nonneg (t * f x + g x)]
    rw [fair_add, fair_add, fair_mul, fair_mul] at h
    dsimp only [a, c, d]
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  change d ^ 2 ≤ a * c
  linarith

lemma sqrt_fair_sq_sub_le {n : ℕ} (f g : V n → ℝ) :
    (√(fair (fun x ↦ f x ^ 2)) - √(fair (fun x ↦ g x ^ 2))) ^ 2 ≤
      fair (fun x ↦ (g x - f x) ^ 2) := by
  have hf : 0 ≤ fair (fun x ↦ f x ^ 2) := fair_nn fun _ ↦ sq_nonneg _
  have hg : 0 ≤ fair (fun x ↦ g x ^ 2) := fair_nn fun _ ↦ sq_nonneg _
  have hcs : fair (fun x ↦ f x * g x) ≤
      √(fair (fun x ↦ f x ^ 2)) * √(fair (fun x ↦ g x ^ 2)) := by
    rw [← sqrt_mul hf]
    exact le_sqrt_of_sq_le (fair_cauchy_schwarz f g)
  have hexp : fair (fun x ↦ (g x - f x) ^ 2) =
      fair (fun x ↦ g x ^ 2) - 2 * fair (fun x ↦ f x * g x) +
        fair (fun x ↦ f x ^ 2) := by
    have he : (fun x ↦ (g x - f x) ^ 2) =
        fun x ↦ (g x ^ 2 + (-2) * (f x * g x)) + f x ^ 2 := by
      funext x; ring
    rw [he, fair_add, fair_add, fair_mul]
    ring
  rw [hexp, sub_sq, sq_sqrt hf, sq_sqrt hg]
  linarith

lemma variance_nonneg {n : ℕ} (f : V n → ℝ) : 0 ≤ variance f := by
  have h := fair_cauchy_schwarz f (fun _ ↦ 1)
  simp only [mul_one, one_pow, fair_const] at h
  unfold variance
  linarith

lemma variance_succ {n : ℕ} (f : V (n + 1) → ℝ) :
    variance f =
      (fair (fun x ↦ f (Fin.cons true x)) - fair (fun x ↦ f (Fin.cons false x))) ^ 2 / 4 +
      (variance (fun x ↦ f (Fin.cons false x)) +
        variance (fun x ↦ f (Fin.cons true x))) / 2 := by
  unfold variance
  rw [fair_succ (fun x ↦ f x ^ 2), fair_succ f]
  ring

/-! ## Two-point and n-dimensional Gross Log-Sobolev inequality -/

private lemma two_point_log_sobolev_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ 2 * log (1 + t) + (1 - t) ^ 2 * log (1 - t) -
      (1 + t ^ 2) * log (1 + t ^ 2) ≤ 2 * t ^ 2 := by
  rcases ht1.eq_or_lt with rfl | htlt
  · have hlog2 : log 2 ≤ 1 := by
      have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    norm_num
    linarith
  · let g : ℝ → ℝ := fun x ↦
      2 * x ^ 2 - (1 + x) ^ 2 * log (1 + x) - (1 - x) ^ 2 * log (1 - x) +
        (1 + x ^ 2) * log (1 + x ^ 2)
    let g' : ℝ → ℝ := fun x ↦
      4 * x - 2 * (1 + x) * log (1 + x) + 2 * (1 - x) * log (1 - x) +
        2 * x * log (1 + x ^ 2)
    let g'' : ℝ → ℝ := fun x ↦
      2 * log ((1 + x ^ 2) / (1 - x ^ 2)) + 4 * x ^ 2 / (1 + x ^ 2)
    have hdg (x : ℝ) (hx : x ∈ Set.Icc 0 t) : HasDerivAt g (g' x) x := by
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x < 1 := hx.2.trans_lt htlt
      have hp : 0 < 1 + x := by linarith
      have hm : 0 < 1 - x := by linarith
      have hq : 0 < 1 + x ^ 2 := by positivity
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x := by
        have h := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h
        rw [show (4 : ℝ) * x = 2 * (2 * x) by ring]
        exact h
      have h2a : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 2) (2 * (1 + x)) x := by
        have h := ((hasDerivAt_id' x).const_add 1).pow 2
        change HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 2) _ x at h
        convert h using 1
        ring
      have h2b : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id' x).const_add 1).log hp.ne'
      have h2 := h2a.mul h2b
      have h3a : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-2 * (1 - x)) x := by
        have h := ((hasDerivAt_id' x).const_sub 1).pow 2
        change HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) _ x at h
        convert h using 1
        ring
      have h3b : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
        simpa using ((hasDerivAt_id' x).const_sub 1).log hm.ne'
      have h3 := h3a.mul h3b
      have h4a : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 1
      have h4b : HasDerivAt (fun y : ℝ ↦ log (1 + y ^ 2)) (2 * x / (1 + x ^ 2)) x :=
        h4a.log hq.ne'
      have h4 := h4a.mul h4b
      have hcomb : HasDerivAt g _ x := ((h1.sub h2).sub h3).add h4
      convert hcomb using 1
      dsimp only [g']
      field_simp [hp.ne', hm.ne', hq.ne']
      ring
    have hdg' (x : ℝ) (hx : x ∈ Set.Icc 0 t) : HasDerivAt g' (g'' x) x := by
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x < 1 := hx.2.trans_lt htlt
      have hp : 0 < 1 + x := by linarith
      have hm : 0 < 1 - x := by linarith
      have hq : 0 < 1 + x ^ 2 := by positivity
      have h1 : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
        simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
      have h2a : HasDerivAt (fun y : ℝ ↦ 2 * (1 + y)) 2 x := by
        simpa using ((hasDerivAt_id' x).const_add 1).const_mul (2 : ℝ)
      have h2b : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id' x).const_add 1).log hp.ne'
      have h2 := h2a.mul h2b
      have h3a : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y)) (-2) x := by
        have h := ((hasDerivAt_id' x).const_sub 1).const_mul (2 : ℝ)
        simpa using h
      have h3b : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
        simpa using ((hasDerivAt_id' x).const_sub 1).log hm.ne'
      have h3 := h3a.mul h3b
      have h4a : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have h4b : HasDerivAt (fun y : ℝ ↦ log (1 + y ^ 2)) (2 * x / (1 + x ^ 2)) x := by
        have h := (hasDerivAt_pow 2 x).const_add 1
        simpa using h.log hq.ne'
      have h4 := h4a.mul h4b
      have hcomb : HasDerivAt g' _ x := ((h1.sub h2).add h3).add h4
      convert hcomb using 1
      dsimp only [g'']
      have h1mx2 : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
      have h1mx2_pos : 0 < 1 - x ^ 2 := by rw [h1mx2]; positivity
      rw [log_div hq.ne' h1mx2_pos.ne', h1mx2, log_mul hp.ne' hm.ne']
      field_simp [hp.ne', hm.ne', hq.ne']
      ring
    have hg'_mono : MonotoneOn g' (Set.Icc 0 t) := by
      have hi := interior_subset (s := Set.Icc (0 : ℝ) t)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx ↦ (hdg' x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdg' x (hi hx)).differentiableAt.differentiableWithinAt)
      intro x hx
      rw [(hdg' x (hi hx)).deriv]
      dsimp only [g'']
      have hx1 : x < 1 := (hi hx).2.trans_lt htlt
      have hx0 : 0 ≤ x := (hi hx).1
      have hden : 0 < 1 - x ^ 2 := by nlinarith
      have hge1 : 1 ≤ (1 + x ^ 2) / (1 - x ^ 2) := by
        rw [one_le_div hden]
        nlinarith
      have hlog : 0 ≤ log ((1 + x ^ 2) / (1 - x ^ 2)) := log_nonneg hge1
      have hfrac : 0 ≤ 4 * x ^ 2 / (1 + x ^ 2) := by positivity
      linarith
    have hg'_nn : ∀ x ∈ Set.Icc 0 t, 0 ≤ g' x := by
      intro x hx
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]
      exact hg'_mono (Set.left_mem_Icc.mpr ht0) hx hx.1
    have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
      have hi := interior_subset (s := Set.Icc (0 : ℝ) t)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx ↦ (hdg x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdg x (hi hx)).differentiableAt.differentiableWithinAt)
      intro x hx
      rw [(hdg x (hi hx)).deriv]
      exact hg'_nn x (hi hx)
    have hgt : 0 ≤ g t := by
      have h0 : g 0 = 0 := by simp [g]
      rw [← h0]
      exact hg_mono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    dsimp only [g] at hgt
    linarith

/-- Sharp two-point logarithmic Sobolev inequality on `{0, 1}`. -/
theorem two_point_log_sobolev {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (xlogx (a ^ 2) + xlogx (b ^ 2)) / 2 - xlogx ((a ^ 2 + b ^ 2) / 2) ≤
      (a - b) ^ 2 / 2 := by
  suffices hmain : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u →
      (xlogx (u ^ 2) + xlogx (v ^ 2)) / 2 - xlogx ((u ^ 2 + v ^ 2) / 2) ≤
        (u - v) ^ 2 / 2 by
    rcases le_total b a with hba | hab
    · exact hmain hb hba
    · have h := hmain ha hab
      have heq1 : (xlogx (a ^ 2) + xlogx (b ^ 2)) / 2 - xlogx ((a ^ 2 + b ^ 2) / 2) =
          (xlogx (b ^ 2) + xlogx (a ^ 2)) / 2 - xlogx ((b ^ 2 + a ^ 2) / 2) := by
        rw [add_comm (xlogx (a ^ 2)), add_comm (a ^ 2)]
      have heq2 : (a - b) ^ 2 / 2 = (b - a) ^ 2 / 2 := by ring
      linarith
  intro u v hv hvu
  have hu : 0 ≤ u := hv.trans hvu
  rcases (add_nonneg hu hv).eq_or_lt with hzero | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, xlogx]
  · let s := (u + v) / 2
    let t := (u - v) / (u + v)
    have hs : 0 < s := by dsimp only [s]; linarith
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvu) hpos.le
    have ht1 : t ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    have hu_eq : u = s * (1 + t) := by
      dsimp only [s, t]; field_simp [hpos.ne']; ring
    have hv_eq : v = s * (1 - t) := by
      dsimp only [s, t]; field_simp [hpos.ne']; ring
    have hdiff : u - v = 2 * s * t := by
      rw [hu_eq, hv_eq]; ring
    have h1 : u ^ 2 = s ^ 2 * (1 + t) ^ 2 := by rw [hu_eq]; ring
    have h2 : v ^ 2 = s ^ 2 * (1 - t) ^ 2 := by rw [hv_eq]; ring
    have h3 : (u ^ 2 + v ^ 2) / 2 = s ^ 2 * (1 + t ^ 2) := by
      rw [h1, h2]; ring
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hx1 : xlogx ((1 + t) ^ 2) = 2 * ((1 + t) ^ 2 * log (1 + t)) := by
      unfold xlogx; rw [log_pow]; ring
    have hx2 : xlogx ((1 - t) ^ 2) = 2 * ((1 - t) ^ 2 * log (1 - t)) := by
      unfold xlogx; rw [log_pow]; ring
    rw [h3, h1, h2, xlogx_mul hs2 (sq_nonneg _), xlogx_mul hs2 (sq_nonneg _),
      xlogx_mul hs2 (by positivity : 0 ≤ 1 + t ^ 2), hx1, hx2, hdiff]
    have hunit := two_point_log_sobolev_unit ht0 ht1
    have hmul := mul_le_mul_of_nonneg_left hunit hs2.le
    unfold xlogx at *
    linarith

lemma writeBit_zero_cons {n : ℕ} (b c : Bool) (x : V n) :
    writeBit 0 c (Fin.cons b x : V (n + 1)) = Fin.cons c x := by
  funext j
  cases j using Fin.cases <;> simp [writeBit]

lemma writeBit_succ_cons {n : ℕ} (i : Fin n) (b c : Bool) (x : V n) :
    writeBit i.succ c (Fin.cons b x : V (n + 1)) = Fin.cons b (writeBit i c x) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [writeBit, (Fin.succ_ne_zero i).symm]
  | succ k => simp [writeBit]

lemma derivAt_zero_cons {n : ℕ} (f : V (n + 1) → ℝ) (b : Bool) (x : V n) :
    derivAt 0 f (Fin.cons b x : V (n + 1)) =
      f (Fin.cons true x) - f (Fin.cons false x) := by
  simp [derivAt, writeBit_zero_cons]

lemma derivAt_succ_cons {n : ℕ} (i : Fin n) (f : V (n + 1) → ℝ) (b : Bool) (x : V n) :
    derivAt i.succ f (Fin.cons b x : V (n + 1)) =
      derivAt i (fun y ↦ f (Fin.cons b y)) x := by
  simp [derivAt, writeBit_succ_cons]

lemma dirichlet_succ {n : ℕ} (f : V (n + 1) → ℝ) :
    dirichlet f =
      fair (fun x ↦ (f (Fin.cons true x) - f (Fin.cons false x)) ^ 2) +
      (dirichlet (fun x ↦ f (Fin.cons false x)) +
        dirichlet (fun x ↦ f (Fin.cons true x))) / 2 := by
  unfold dirichlet
  rw [Fin.sum_univ_succ]
  have h0 : fair (fun x : V (n + 1) ↦ derivAt 0 f x ^ 2) =
      fair (fun x : V n ↦ (f (Fin.cons true x) - f (Fin.cons false x)) ^ 2) := by
    rw [fair_succ]
    simp only [derivAt_zero_cons]
    ring
  have hrest : ∑ i : Fin n, fair (fun x : V (n + 1) ↦ derivAt i.succ f x ^ 2) =
      (∑ i : Fin n, fair (fun x : V n ↦ derivAt i (fun y ↦ f (Fin.cons false y)) x ^ 2) +
       ∑ i : Fin n, fair (fun x : V n ↦ derivAt i (fun y ↦ f (Fin.cons true y)) x ^ 2)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [fair_succ]
    simp only [derivAt_succ_cons]
  rw [h0, hrest]

lemma ent_sq_succ {n : ℕ} (f : V (n + 1) → ℝ) :
    let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
    let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
    let a := √(fair (fun x ↦ f0 x ^ 2))
    let b := √(fair (fun x ↦ f1 x ^ 2))
    ent (fun x ↦ f x ^ 2) =
      (ent (fun x ↦ f0 x ^ 2) + ent (fun x ↦ f1 x ^ 2)) / 2 +
      ((xlogx (a ^ 2) + xlogx (b ^ 2)) / 2 - xlogx ((a ^ 2 + b ^ 2) / 2)) := by
  intro f0 f1 a b
  have ha2 : a ^ 2 = fair (fun x ↦ f0 x ^ 2) := sq_sqrt (fair_nn fun _ ↦ sq_nonneg _)
  have hb2 : b ^ 2 = fair (fun x ↦ f1 x ^ 2) := sq_sqrt (fair_nn fun _ ↦ sq_nonneg _)
  unfold ent
  rw [fair_succ (fun x ↦ xlogx (f x ^ 2)), fair_succ (fun x ↦ f x ^ 2), ha2, hb2]
  dsimp only [f0, f1]
  ring

/-- Gross's logarithmic Sobolev inequality on the uniform Boolean cube `{0, 1}^n`. -/
theorem cube_log_sobolev : ∀ {n : ℕ} (f : V n → ℝ),
    ent (fun x ↦ f x ^ 2) ≤ dirichlet f / 2
  | 0, f => by
    simp [ent, dirichlet, fair_zero_dim]
  | n + 1, f => by
    let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
    let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
    let a := √(fair (fun x ↦ f0 x ^ 2))
    let b := √(fair (fun x ↦ f1 x ^ 2))
    have ih0 := cube_log_sobolev f0
    have ih1 := cube_log_sobolev f1
    have h2pt := two_point_log_sobolev (sqrt_nonneg _) (sqrt_nonneg _) (a := a) (b := b)
    have hcs : (a - b) ^ 2 ≤ fair (fun x ↦ (f1 x - f0 x) ^ 2) :=
      sqrt_fair_sq_sub_le f0 f1
    have hent := ent_sq_succ f
    have hdir := dirichlet_succ f
    dsimp only [f0, f1, a, b] at hent hcs h2pt ih0 ih1 hdir ⊢
    linarith

/-! ## Inductive martingale decomposition and orthogonality -/

/-- Martingale difference sequence `Δ_i f = E[f | x_{≤ i}] - E[f | x_{< i}]`
defined directly by recursion on dimension. -/
def martDiff : ∀ {n : ℕ}, (V n → ℝ) → Fin n → V n → ℝ
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, f, i, x =>
    let f0 : V _ → ℝ := fun y ↦ f (Fin.cons false y)
    let f1 : V _ → ℝ := fun y ↦ f (Fin.cons true y)
    Fin.cases
      (if x 0 then (fair f1 - fair f0) / 2 else (fair f0 - fair f1) / 2)
      (fun j ↦ if x 0 then martDiff f1 j (fun k ↦ x k.succ)
               else martDiff f0 j (fun k ↦ x k.succ))
      i

lemma martDiff_zero_cons {n : ℕ} (f : V (n + 1) → ℝ) (b : Bool) (x : V n) :
    martDiff f 0 (Fin.cons b x : V (n + 1)) =
      if b then (fair (fun y ↦ f (Fin.cons true y)) - fair (fun y ↦ f (Fin.cons false y))) / 2
      else (fair (fun y ↦ f (Fin.cons false y)) - fair (fun y ↦ f (Fin.cons true y))) / 2 := by
  simp [martDiff]

lemma martDiff_succ_cons {n : ℕ} (f : V (n + 1) → ℝ) (j : Fin n) (b : Bool) (x : V n) :
    martDiff f j.succ (Fin.cons b x : V (n + 1)) =
      martDiff (fun y ↦ f (Fin.cons b y)) j x := by
  cases b <;> simp [martDiff]

lemma martDiff_sub : ∀ {n : ℕ} (f g : V n → ℝ) (i : Fin n) (x : V n),
    martDiff (fun y ↦ f y - g y) i x = martDiff f i x - martDiff g i x
  | 0, _, _, i, _ => Fin.elim0 i
  | _ + 1, f, g, i, x => by
    have hx : x = Fin.cons (x 0) (fun k ↦ x k.succ) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hx]
    cases i using Fin.cases with
    | zero =>
      cases x 0 <;> simp [martDiff_zero_cons, fair_sub] <;> ring
    | succ j =>
      simp only [martDiff_succ_cons]
      exact martDiff_sub (fun y ↦ f (Fin.cons (x 0) y)) (fun y ↦ g (Fin.cons (x 0) y)) j _

lemma sum_martDiff_sq : ∀ {n : ℕ} (f : V n → ℝ),
    ∑ i : Fin n, fair (fun x ↦ martDiff f i x ^ 2) = variance f
  | 0, f => by
    simp [variance, fair_zero_dim]
  | n + 1, f => by
    let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
    let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
    rw [Fin.sum_univ_succ]
    have h0 : fair (fun x : V (n + 1) ↦ martDiff f 0 x ^ 2) =
        (fair f1 - fair f0) ^ 2 / 4 := by
      rw [fair_succ]
      simp only [martDiff_zero_cons, Bool.false_eq_true, ↓reduceIte, fair_const]
      dsimp only [f0, f1]
      ring
    have hrest : ∑ j : Fin n, fair (fun x : V (n + 1) ↦ martDiff f j.succ x ^ 2) =
        (variance f0 + variance f1) / 2 := by
      rw [← sum_martDiff_sq f0, ← sum_martDiff_sq f1, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [fair_succ]
      simp only [martDiff_succ_cons]
      rfl
    rw [h0, hrest, variance_succ]

lemma fair_abs_martDiff_le : ∀ {n : ℕ} (f : V n → ℝ) (i : Fin n),
    fair (fun x ↦ |martDiff f i x|) ≤ absDerivMean i f / 2
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    cases i using Fin.cases with
    | zero =>
      let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
      let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
      have hlhs : fair (fun x : V (n + 1) ↦ |martDiff f 0 x|) =
          |fair f1 - fair f0| / 2 := by
        rw [fair_succ]
        simp only [martDiff_zero_cons, Bool.false_eq_true, ↓reduceIte, fair_const]
        have hneg : |(fair f0 - fair f1) / 2| = |(fair f1 - fair f0) / 2| := by
          rw [show (fair f0 - fair f1) / 2 = -((fair f1 - fair f0) / 2) by ring, abs_neg]
        rw [hneg, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        dsimp only [f0, f1]
        ring
      have hrhs : absDerivMean 0 f = fair (fun x : V n ↦ |f1 x - f0 x|) := by
        unfold absDerivMean
        rw [fair_succ]
        simp only [derivAt_zero_cons]
        dsimp only [f0, f1]
        ring
      rw [hlhs, hrhs]
      have hsub : fair f1 - fair f0 = fair (fun x ↦ f1 x - f0 x) := (fair_sub f1 f0).symm
      rw [hsub]
      linarith only [abs_fair_le (fun x ↦ f1 x - f0 x)]
    | succ j =>
      let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
      let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
      have ih0 := fair_abs_martDiff_le f0 j
      have ih1 := fair_abs_martDiff_le f1 j
      have hlhs : fair (fun x : V (n + 1) ↦ |martDiff f j.succ x|) =
          (fair (fun x ↦ |martDiff f0 j x|) + fair (fun x ↦ |martDiff f1 j x|)) / 2 := by
        rw [fair_succ]
        simp only [martDiff_succ_cons]
        rfl
      have hrhs : absDerivMean j.succ f = (absDerivMean j f0 + absDerivMean j f1) / 2 := by
        unfold absDerivMean
        rw [fair_succ]
        simp only [derivAt_succ_cons]
        rfl
      rw [hlhs, hrhs]
      linarith

lemma sum_dirichlet_abs_martDiff_le : ∀ {n : ℕ} (f : V n → ℝ),
    ∑ i : Fin n, dirichlet (fun x ↦ |martDiff f i x|) ≤ dirichlet f - 4 * variance f
  | 0, f => by
    simp [dirichlet, variance, fair_zero_dim]
  | n + 1, f => by
    let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
    let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
    rw [Fin.sum_univ_succ]
    have hconst0 : dirichlet (fun x : V (n + 1) ↦ |martDiff f 0 x|) = 0 := by
      unfold dirichlet
      refine sum_eq_zero fun k _ ↦ ?_
      have hder0 : ∀ x : V (n + 1), derivAt k (fun y ↦ |martDiff f 0 y|) x = 0 := by
        intro x
        have hconst : ∀ y : V (n + 1), |martDiff f 0 y| = |fair f1 - fair f0| / 2 := by
          intro y
          have hy : y = Fin.cons (y 0) (fun r ↦ y r.succ) := by
            funext r; cases r using Fin.cases <;> rfl
          rw [hy, martDiff_zero_cons]
          cases y 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (fair f0 - fair f1) / 2 = -((fair f1 - fair f0) / 2) by ring, abs_neg,
              abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
          · simp only [↓reduceIte, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
            rfl
        simp [derivAt, hconst]
      simp [hder0]
    have hsplit : ∑ j : Fin n, dirichlet (fun x : V (n + 1) ↦ |martDiff f j.succ x|) =
        (∑ j : Fin n, fair (fun x : V n ↦ (|martDiff f1 j x| - |martDiff f0 j x|) ^ 2)) +
        ((∑ j : Fin n, dirichlet (fun x ↦ |martDiff f0 j x|)) +
         (∑ j : Fin n, dirichlet (fun x ↦ |martDiff f1 j x|))) / 2 := by
      rw [← sum_add_distrib, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [dirichlet_succ]
      simp only [martDiff_succ_cons]
      ring
    have hhead : ∑ j : Fin n,
        fair (fun x : V n ↦ (|martDiff f1 j x| - |martDiff f0 j x|) ^ 2) ≤
        fair (fun x : V n ↦ (f1 x - f0 x) ^ 2) - (fair f1 - fair f0) ^ 2 := by
      have hstep : ∑ j : Fin n,
          fair (fun x : V n ↦ (|martDiff f1 j x| - |martDiff f0 j x|) ^ 2) ≤
          ∑ j : Fin n, fair (fun x : V n ↦ martDiff (fun y ↦ f1 y - f0 y) j x ^ 2) := by
        refine sum_le_sum fun j _ ↦ fair_mono fun x ↦ ?_
        rw [martDiff_sub f1 f0 j x]
        have htri := abs_sub_abs_le_abs_sub (martDiff f1 j x) (martDiff f0 j x)
        have hsq : |(|martDiff f1 j x| - |martDiff f0 j x|)| ≤
            |martDiff f1 j x - martDiff f0 j x| := by
          rw [abs_le]
          constructor
          · have h2 := abs_sub_abs_le_abs_sub (martDiff f0 j x) (martDiff f1 j x)
            rw [abs_sub_comm] at h2
            linarith
          · exact htri
        exact sq_le_sq.mpr hsq
      rw [sum_martDiff_sq (fun y ↦ f1 y - f0 y)] at hstep
      unfold variance at hstep
      rw [fair_sub f1 f0] at hstep
      exact hstep
    have ih0 := sum_dirichlet_abs_martDiff_le f0
    have ih1 := sum_dirichlet_abs_martDiff_le f1
    rw [hconst0, zero_add, hsplit, dirichlet_succ f, variance_succ f]
    dsimp only [f0, f1] at ih0 ih1 hhead ⊢
    linarith

lemma sum_ent_martDiff_sq_le {n : ℕ} (f : V n → ℝ) :
    ∑ i : Fin n, ent (fun x ↦ martDiff f i x ^ 2) ≤
      dirichlet f / 2 - 2 * variance f := by
  calc ∑ i : Fin n, ent (fun x ↦ martDiff f i x ^ 2)
      = ∑ i : Fin n, ent (fun x ↦ |martDiff f i x| ^ 2) := by
          refine sum_congr rfl fun i _ ↦ ?_
          simp only [sq_abs]
    _ ≤ ∑ i : Fin n, dirichlet (fun x ↦ |martDiff f i x|) / 2 :=
          sum_le_sum fun i _ ↦ cube_log_sobolev (fun x ↦ |martDiff f i x|)
    _ = (∑ i : Fin n, dirichlet (fun x ↦ |martDiff f i x|)) / 2 := by
          rw [sum_div]
    _ ≤ (dirichlet f - 4 * variance f) / 2 := by
          linarith only [sum_dirichlet_abs_martDiff_le f]
    _ = dirichlet f / 2 - 2 * variance f := by ring

/-! ## Jensen lower bound for `ent (g^2)` and Log-Sum inequality -/

private lemma xlog_div_ge {t m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) :
    t - m ≤ t * log (t / m) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp; linarith
  · have h := log_le_sub_one_of_pos (div_pos hm ht')
    have hmul := mul_le_mul_of_nonneg_left h ht'.le
    have hlog : log (m / t) = -log (t / m) := by
      rw [log_div hm.ne' ht'.ne', log_div ht'.ne' hm.ne']
      ring
    rw [hlog, mul_sub, mul_div_cancel₀ _ ht'.ne', mul_one] at hmul
    linarith

/-- Elementary Jensen lower bound: `E[g^2] log(E[g^2] / (E[g])^2) ≤ Ent(g^2)`. -/
theorem ent_sq_ge {n : ℕ} {g : V n → ℝ} (hnn : ∀ x, 0 ≤ g x) (hg : 0 < fair g) :
    fair (fun x ↦ g x ^ 2) * log (fair (fun x ↦ g x ^ 2) / fair g ^ 2) ≤
      ent (fun x ↦ g x ^ 2) := by
  have hg2_pos : 0 < fair (fun x ↦ g x ^ 2) := by
    have hcs := fair_cauchy_schwarz g (fun _ ↦ 1)
    simp only [mul_one, one_pow, fair_const] at hcs
    have hsq : 0 < fair g ^ 2 := sq_pos_of_pos hg
    linarith
  let m := fair (fun x ↦ g x ^ 2) / fair g
  have hm : 0 < m := div_pos hg2_pos hg
  have hpoint : ∀ x : V n,
      g x ^ 2 - m * g x ≤ g x ^ 2 * log (g x / m) := by
    intro x
    have h := mul_le_mul_of_nonneg_left (xlog_div_ge (hnn x) hm) (hnn x)
    linarith [h]
  have hfair := fair_mono hpoint
  have hlhs : fair (fun x ↦ g x ^ 2 - m * g x) = 0 := by
    rw [fair_sub, fair_mul]
    dsimp only [m]
    field_simp [hg.ne']
    ring
  have hrhs : fair (fun x ↦ g x ^ 2 * log (g x / m)) =
      fair (fun x ↦ xlogx (g x ^ 2)) / 2 - fair (fun x ↦ g x ^ 2) * log m := by
    have hpoint_eq : (fun x : V n ↦ g x ^ 2 * log (g x / m)) =
        fun x : V n ↦ (1 / 2 : ℝ) * xlogx (g x ^ 2) - log m * g x ^ 2 := by
      funext x
      rcases (hnn x).eq_or_lt with hx0 | hxpos
      · simp [← hx0, xlogx]
      · unfold xlogx
        rw [log_div hxpos.ne' hm.ne', log_pow]
        ring
    rw [hpoint_eq, fair_sub, fair_mul, fair_mul]
    ring
  rw [hlhs, hrhs] at hfair
  have hlogm : 2 * log m - log (fair (fun x ↦ g x ^ 2)) =
      log (fair (fun x ↦ g x ^ 2) / fair g ^ 2) := by
    dsimp only [m]
    rw [log_div hg2_pos.ne' hg.ne', log_div hg2_pos.ne' (sq_pos_of_pos hg).ne', log_pow]
    ring
  unfold ent xlogx
  have h1 : 2 * (fair (fun x ↦ g x ^ 2) * log m) ≤
      fair (fun x ↦ g x ^ 2 * log (g x ^ 2)) := by
    unfold xlogx at hfair
    linarith
  have h2 : fair (fun x ↦ g x ^ 2) * (2 * log m - log (fair (fun x ↦ g x ^ 2))) ≤
      fair (fun x ↦ g x ^ 2 * log (g x ^ 2)) -
        fair (fun x ↦ g x ^ 2) * log (fair (fun x ↦ g x ^ 2)) := by
    linarith
  rwa [hlogm] at h2

/-- Finite log-sum inequality. -/
theorem log_sum_ineq {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, 0 < a i → 0 < b i)
    (hA : 0 < ∑ i ∈ s, a i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * log (a i / b i) := by
  let A := ∑ i ∈ s, a i
  let B := ∑ i ∈ s, b i
  have hterm : ∀ i ∈ s, a i * log (A / B) - a i * log (a i / b i) ≤ (A / B) * b i - a i := by
    intro i hi
    rcases (ha i hi).eq_or_lt with hai0 | haipos
    · rw [← hai0]
      simp only [zero_mul, sub_self, sub_zero]
      exact mul_nonneg (div_pos hA hB).le (hb i hi)
    · have hbipos := hab i hi haipos
      have hlog := log_le_sub_one_of_pos (div_pos (mul_pos hbipos hA) (mul_pos haipos hB))
      have hmul := mul_le_mul_of_nonneg_left hlog haipos.le
      have hlogeq : log ((b i * A) / (a i * B)) = log (A / B) - log (a i / b i) := by
        rw [log_div (mul_pos hbipos hA).ne' (mul_pos haipos hB).ne',
          log_mul hbipos.ne' hA.ne', log_mul haipos.ne' hB.ne',
          log_div hA.ne' hB.ne', log_div haipos.ne' hbipos.ne']
        ring
      have hrhs : a i * ((b i * A) / (a i * B) - 1) = (A / B) * b i - a i := by
        field_simp [haipos.ne', hB.ne']
      rw [hlogeq, hrhs] at hmul
      linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum] at hsum
  have hcancel : (A / B) * B - A = 0 := by
    rw [div_mul_cancel₀ _ hB.ne', sub_self]
  change A * log (A / B) - ∑ i ∈ s, a i * log (a i / b i) ≤ (A / B) * B - A at hsum
  linarith

/-! ## Sharp Falik–Samorodnitsky inequality -/

/-- Sharp Falik–Samorodnitsky inequality for any real function on `{0, 1}^n`:
`2 * Var(f) * (2 + log (4 * Var(f) / ∑ i, (E[|D_i f|])^2)) ≤ ∑ i, E[(D_i f)^2]`. -/
theorem falik_samorodnitsky {n : ℕ} (f : V n → ℝ) (hv : 0 < variance f) :
    2 * variance f * (2 + log (4 * variance f / ∑ i : Fin n, absDerivMean i f ^ 2)) ≤
      dirichlet f := by
  let a : Fin n → ℝ := fun i ↦ fair (fun x ↦ martDiff f i x ^ 2)
  let b : Fin n → ℝ := fun i ↦ (absDerivMean i f / 2) ^ 2
  have ha_nn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ a i := fun _ _ ↦ fair_nn fun _ ↦ sq_nonneg _
  have hb_nn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ b i := fun _ _ ↦ sq_nonneg _
  have hab : ∀ i ∈ (univ : Finset (Fin n)), 0 < a i → 0 < b i := by
    intro i _ hai
    have hmean_pos : 0 < fair (fun x ↦ |martDiff f i x|) := by
      by_contra hle
      have h0 : fair (fun x ↦ |martDiff f i x|) = 0 :=
        le_antisymm (not_lt.mp hle) (fair_nn fun _ ↦ abs_nonneg _)
      have hall := (fair_eq_zero_iff_nonneg (fun _ ↦ abs_nonneg _)).mp h0
      have ha0 : a i = 0 := by
        refine (fair_eq_zero_iff_nonneg (fun _ ↦ sq_nonneg _)).mpr fun x ↦ ?_
        have hx : martDiff f i x = 0 := abs_eq_zero.mp (hall x)
        simp [hx]
      linarith
    have hbound : fair (fun x ↦ |martDiff f i x|) ≤ absDerivMean i f / 2 :=
      fair_abs_martDiff_le f i
    exact sq_pos_of_pos (lt_of_lt_of_le hmean_pos hbound)
  have hA_eq : ∑ i : Fin n, a i = variance f := sum_martDiff_sq f
  have hA_pos : 0 < ∑ i : Fin n, a i := by rwa [hA_eq]
  have hB_pos : 0 < ∑ i : Fin n, b i := by
    obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ (univ : Finset (Fin n)), 0 < a i := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : Fin n, a i ≤ 0 := sum_nonpos hall
      linarith
    exact sum_pos' hb_nn ⟨i₀, mem_univ i₀, hab i₀ (mem_univ i₀) hi₀⟩
  have hterm : ∀ i ∈ (univ : Finset (Fin n)),
      a i * log (a i / b i) ≤ ent (fun x ↦ martDiff f i x ^ 2) := by
    intro i hi
    rcases (ha_nn i hi).eq_or_lt with hai0 | haipos
    · have hzero : ∀ x : V n, martDiff f i x ^ 2 = 0 :=
        (fair_eq_zero_iff_nonneg (fun _ ↦ sq_nonneg _)).mp hai0.symm
      simp only [← hai0, zero_mul, ent, hzero, xlogx_zero, fair_const, sub_self, le_refl]
    · have hmean_pos : 0 < fair (fun x ↦ |martDiff f i x|) := by
        by_contra hle
        have h0 : fair (fun x ↦ |martDiff f i x|) = 0 :=
          le_antisymm (not_lt.mp hle) (fair_nn fun _ ↦ abs_nonneg _)
        have hall := (fair_eq_zero_iff_nonneg (fun _ ↦ abs_nonneg _)).mp h0
        have ha0 : a i = 0 :=
          (fair_eq_zero_iff_nonneg (fun _ ↦ sq_nonneg _)).mpr fun x ↦ by
            simp [abs_eq_zero.mp (hall x)]
        linarith
      have hbi_pos : 0 < b i := hab i hi haipos
      have hbi_ge : fair (fun x ↦ |martDiff f i x|) ^ 2 ≤ b i :=
        pow_le_pow_left₀ hmean_pos.le (fair_abs_martDiff_le f i) 2
      have hdiv : a i / b i ≤ a i / fair (fun x ↦ |martDiff f i x|) ^ 2 :=
        div_le_div_of_nonneg_left haipos.le (sq_pos_of_pos hmean_pos) hbi_ge
      have hlog : log (a i / b i) ≤ log (a i / fair (fun x ↦ |martDiff f i x|) ^ 2) :=
        log_le_log (div_pos haipos hbi_pos) hdiv
      have hj := ent_sq_ge (g := fun x ↦ |martDiff f i x|) (fun _ ↦ abs_nonneg _) hmean_pos
      simp only [sq_abs] at hj
      exact (mul_le_mul_of_nonneg_left hlog haipos.le).trans hj
  have hlogsum := log_sum_ineq univ ha_nn hb_nn hab hA_pos hB_pos
  have hent_le := sum_ent_martDiff_sq_le f
  have hchain : variance f * log (variance f / ∑ i : Fin n, b i) ≤
      dirichlet f / 2 - 2 * variance f := by
    calc variance f * log (variance f / ∑ i : Fin n, b i)
        = (∑ i : Fin n, a i) * log ((∑ i : Fin n, a i) / ∑ i : Fin n, b i) := by rw [hA_eq]
      _ ≤ ∑ i : Fin n, a i * log (a i / b i) := hlogsum
      _ ≤ ∑ i : Fin n, ent (fun x ↦ martDiff f i x ^ 2) := sum_le_sum hterm
      _ ≤ dirichlet f / 2 - 2 * variance f := hent_le
  have hB_eq : ∑ i : Fin n, b i = (∑ i : Fin n, absDerivMean i f ^ 2) / 4 := by
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [b]
    ring
  have hdiv_eq : variance f / ∑ i : Fin n, b i =
      4 * variance f / ∑ i : Fin n, absDerivMean i f ^ 2 := by
    rw [hB_eq]
    ring
  rw [hdiv_eq] at hchain
  linarith

/-! ## Specialization to monotone Boolean predicates -/

lemma fair_ind_eq_prob {n : ℕ} (P : V n → Prop) :
    fair (fun x ↦ ind (P x)) = prob P := rfl

lemma variance_ind_pred {n : ℕ} (P : V n → Prop) :
    variance (fun x ↦ ind (P x)) = prob P * (1 - prob P) := by
  have hsq : (fun x : V n ↦ ind (P x) ^ 2) = fun x : V n ↦ ind (P x) := by
    funext x
    unfold ind
    split <;> norm_num
  unfold variance
  rw [hsq, fair_ind_eq_prob]
  ring

lemma writeBit_false_le_true {n : ℕ} (i : Fin n) (x : V n) :
    writeBit i false x ≤ writeBit i true x := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [writeBit]
  · simp [writeBit, hj]

lemma derivAt_ind_mono_zero_or_one {n : ℕ} {P : V n → Prop} (hm : Monotone P)
    (i : Fin n) (x : V n) :
    derivAt i (fun y ↦ ind (P y)) x = 0 ∨ derivAt i (fun y ↦ ind (P y)) x = 1 := by
  unfold derivAt
  by_cases h0 : P (writeBit i false x)
  · have h1 : P (writeBit i true x) := hm (writeBit_false_le_true i x) h0
    simp [yes h0, yes h1]
  · by_cases h1 : P (writeBit i true x)
    · simp [no h0, yes h1]
    · simp [no h0, no h1]

lemma derivAt_ind_mono_nonneg {n : ℕ} {P : V n → Prop} (hm : Monotone P)
    (i : Fin n) (x : V n) :
    0 ≤ derivAt i (fun y ↦ ind (P y)) x := by
  rcases derivAt_ind_mono_zero_or_one hm i x with h | h <;> linarith

lemma derivAt_ind_mono_sq {n : ℕ} {P : V n → Prop} (hm : Monotone P)
    (i : Fin n) (x : V n) :
    derivAt i (fun y ↦ ind (P y)) x ^ 2 = derivAt i (fun y ↦ ind (P y)) x := by
  rcases derivAt_ind_mono_zero_or_one hm i x with h | h <;> simp [h]

lemma fair_writeBit_true_eq_winner {n : ℕ} {P : V n → Prop} (hm : Monotone P) (i : Fin n) :
    fair (fun x ↦ ind (P (writeBit i true x))) = prob (Winner P {i}) := by
  have he : ∀ x : V n, writeBit i true x = forceOn {i} x := by
    intro x; funext j; by_cases hj : j = i <;> simp [writeBit, forceOn, hj]
  have hp : (fun x : V n ↦ ind (P (writeBit i true x))) = fun x ↦ ind (Winner P {i} x) := by
    funext x
    rw [he x]
    exact congrArg ind (propext (force_wins hm {i} x))
  rw [hp]
  rfl

lemma fair_writeBit_sum {n : ℕ} (f : V n → ℝ) (i : Fin n) :
    fair (fun x ↦ f (writeBit i true x)) + fair (fun x ↦ f (writeBit i false x)) =
      2 * fair f := by
  have hflip : fair (fun x ↦ f (flipAt i x)) = fair f := by
    have h := flip_fair i (fun x ↦ f x)
    exact h
  have hpoint : ∀ x : V n,
      f (writeBit i true x) + f (writeBit i false x) = f x + f (flipAt i x) := by
    intro x
    cases hxi : x i
    · have h0 : writeBit i false x = x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [writeBit, hxi]
        · simp [writeBit, hj]
      have h1 : writeBit i true x = flipAt i x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [writeBit, flipAt, hxi]
        · simp [writeBit, flipAt, hj]
      rw [h0, h1, add_comm]
    · have h1 : writeBit i true x = x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [writeBit, hxi]
        · simp [writeBit, hj]
      have h0 : writeBit i false x = flipAt i x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [writeBit, flipAt, hxi]
        · simp [writeBit, flipAt, hj]
      rw [h0, h1]
  have hsum : fair (fun x ↦ f (writeBit i true x) + f (writeBit i false x)) =
      fair (fun x ↦ f x + f (flipAt i x)) :=
    congrArg fair (funext hpoint)
  rw [fair_add, fair_add, hflip] at hsum
  linarith

lemma absDerivMean_ind_mono {n : ℕ} {P : V n → Prop} (hm : Monotone P) (i : Fin n) :
    absDerivMean i (fun x ↦ ind (P x)) = 2 * (prob (Winner P {i}) - prob P) := by
  unfold absDerivMean
  have habs : (fun x : V n ↦ |derivAt i (fun y ↦ ind (P y)) x|) =
      fun x : V n ↦ derivAt i (fun y ↦ ind (P y)) x := by
    funext x
    exact abs_of_nonneg (derivAt_ind_mono_nonneg hm i x)
  rw [habs]
  unfold derivAt
  rw [fair_sub]
  have hsum := fair_writeBit_sum (fun x ↦ ind (P x)) i
  rw [fair_writeBit_true_eq_winner hm i] at hsum ⊢
  change prob (Winner P {i}) + fair (fun x ↦ ind (P (writeBit i false x))) = 2 * prob P at hsum
  linarith

lemma dirichlet_ind_mono {n : ℕ} {P : V n → Prop} (hm : Monotone P) (hp : 0 < prob P) :
    dirichlet (fun x ↦ ind (P x)) = 2 * prob P * gainSum P := by
  unfold dirichlet gainSum
  have hterm : ∀ i : Fin n,
      fair (fun x ↦ derivAt i (fun y ↦ ind (P y)) x ^ 2) =
        2 * (prob (Winner P {i}) - prob P) := by
    intro i
    have hsq : (fun x : V n ↦ derivAt i (fun y ↦ ind (P y)) x ^ 2) =
        fun x : V n ↦ |derivAt i (fun y ↦ ind (P y)) x| := by
      funext x
      rw [derivAt_ind_mono_sq hm i x, abs_of_nonneg (derivAt_ind_mono_nonneg hm i x)]
    rw [hsq]
    exact absDerivMean_ind_mono hm i
  simp_rw [hterm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  field_simp [hp.ne']

/-- Sharp Falik–Samorodnitsky lower bound on `gainSum P` for every monotone predicate. -/
theorem falik_samorodnitsky_gainSum {n : ℕ} {P : V n → Prop}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1) :
    (1 - prob P) *
      (2 + log (prob P * (1 - prob P) /
        ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2)) ≤ gainSum P := by
  have hv : 0 < variance (fun x ↦ ind (P x)) := by
    rw [variance_ind_pred]
    exact mul_pos hp0 (sub_pos.mpr hp1)
  have hfs := falik_samorodnitsky (fun x ↦ ind (P x)) hv
  rw [variance_ind_pred, dirichlet_ind_mono hm hp0] at hfs
  have hsum : ∑ i : Fin n, absDerivMean i (fun x ↦ ind (P x)) ^ 2 =
      4 * ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [absDerivMean_ind_mono hm i]
    ring
  rw [hsum] at hfs
  have hratio : 4 * (prob P * (1 - prob P)) /
      (4 * ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2) =
      prob P * (1 - prob P) / ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 := by
    ring
  rw [hratio] at hfs
  have hmul : 2 * prob P * ((1 - prob P) *
      (2 + log (prob P * (1 - prob P) /
        ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2))) ≤
      2 * prob P * gainSum P := by
    linarith
  exact le_of_mul_le_mul_left hmul (by positivity)

end P358.Rate
end
