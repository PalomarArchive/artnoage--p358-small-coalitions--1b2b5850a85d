module

public import Mathlib

@[expose] public section


/-!
# Erasure Channel Hypercontractivity (`RateErasureBit.lean`)

Standalone proof of the one-bit and product-cube erasure hypercontractivity inequality (4)
from `bourgain/P358/Erasure.md`:

For `0 ≤ t ≤ 1`, `1 < q ≤ 2`, `p = 1 + t * (q - 1)`, and any nonnegative function
`h : (Fin n → Bool) → ℝ`,
```
‖K_t h‖_q ≤ ‖h‖_p,
```
where `K_t h` is the conditional expectation of `h` after independently retaining each
coordinate with probability `t` (seeing both the mask and the retained bits).

## Proof structure
1. **Elementary second-derivative comparison (`second_deriv_antitone`)**:
   for `1 < p ≤ q ≤ 2` and `0 ≤ x < 1`,
   `(1 + x)^(q - 2) + (1 - x)^(q - 2) ≤ (1 + x)^(p - 2) + (1 - x)^(p - 2)`,
   proved purely algebraically from `(1 - x) * (1 + x) ≤ 1` without differentiating in the exponent.
2. **Normalized moment monotonicity (`normalized_moment_antitone`)**:
   integrating twice via `monotoneOn_of_deriv_nonneg` yields
   `(moment q x - 1) / (q * (q - 1)) ≤ (moment p x - 1) / (p * (p - 1))` on `[0, 1]`.
3. **One-bit erasure inequality (`one_bit_normalized`, `one_bit_erasure_pow`,
   `one_bit_erasure_pow_of_t`, `one_bit_erasure_norm`)**:
   combining step 2 with Bernoulli's inequality `1 + r * (y - 1) ≤ y ^ r` (`r = q / p ≥ 1`,
   `y = moment p x ≥ 1`) gives
   `(1 - t) * ((a + b) / 2) ^ q + t * ((a ^ q + b ^ q) / 2) ≤ ((a ^ p + b ^ p) / 2) ^ (q / p)`
   for all `a, b ≥ 0`.
4. **Full product cube (`erasure_cube_pow`, `erasure_cube_norm`)**:
   induction on dimension `n` using the elementary two-term weighted Minkowski inequality
   (`two_term_minkowski_rpow`) for `r = q / p ≥ 1`, together with the explicit characterization
   `erasureCond_eq_avg` of `erasureCond` as the conditional average over compatible inputs.
-/

noncomputable section

namespace P358.Erasure

open Real Finset

/-! ### 1. Normalized one-bit moments and Bernoulli's inequality -/

/-- Symmetric one-bit `r`-th moment `((1 + x)^r + (1 - x)^r) / 2`. -/
def moment (r x : ℝ) : ℝ :=
  ((1 + x) ^ r + (1 - x) ^ r) / 2

/-- Normalized excess moment `(moment r x - 1) / (r * (r - 1))`. -/
private def normMom (r x : ℝ) : ℝ :=
  (moment r x - 1) / (r * (r - 1))

/-- First derivative of `normMom r` on `[0, 1)`. -/
private def normMomDeriv (r x : ℝ) : ℝ :=
  ((1 + x) ^ (r - 1) - (1 - x) ^ (r - 1)) / (2 * (r - 1))

/-- Second derivative of `normMom r` on `[0, 1)`. -/
private def normMomDeriv2 (r x : ℝ) : ℝ :=
  ((1 + x) ^ (r - 2) + (1 - x) ^ (r - 2)) / 2

lemma moment_ge_one {r x : ℝ} (hr : 1 ≤ r) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 ≤ moment r x := by
  have hconv := convexOn_rpow hr
  have h1 : (1 + x : ℝ) ∈ Set.Ici (0 : ℝ) := by simp; linarith
  have h2 : (1 - x : ℝ) ∈ Set.Ici (0 : ℝ) := by simp; linarith
  have h := hconv.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (1 + x) + (1 / 2 : ℝ) • (1 - x) = 1 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at h
  dsimp only at h
  rw [Real.one_rpow] at h
  calc (1 : ℝ) ≤ (1 / 2 : ℝ) • (1 + x) ^ r + (1 / 2 : ℝ) • (1 - x) ^ r := h
    _ = moment r x := by simp only [moment, smul_eq_mul]; ring

/-- Bernoulli's inequality for real exponents `r ≥ 1` and bases `y ≥ 1`. -/
lemma bernoulli_rpow {r y : ℝ} (hr : 1 ≤ r) (hy : 1 ≤ y) :
    1 + r * (y - 1) ≤ y ^ r := by
  let g : ℝ → ℝ := fun z => z ^ r - 1 - r * (z - 1)
  have hderiv : ∀ z ∈ Set.Ici (1 : ℝ), HasDerivAt g (r * (z ^ (r - 1) - 1)) z := by
    intro z hz
    have hzpos : (0 : ℝ) < z := lt_of_lt_of_le zero_lt_one hz
    have h1 : HasDerivAt (fun w : ℝ => w ^ r) (r * z ^ (r - 1)) z := by
      simpa using (hasDerivAt_id' z).rpow_const (p := r) (Or.inl (ne_of_gt hzpos))
    have h2 : HasDerivAt (fun w : ℝ => r * (w - 1)) (r * 1) z :=
      ((hasDerivAt_id' z).sub_const (1 : ℝ)).const_mul r
    have h3 : HasDerivAt g (r * z ^ (r - 1) - r * 1) z := (h1.sub_const (1 : ℝ)).sub h2
    have h4 : r * z ^ (r - 1) - r * 1 = r * (z ^ (r - 1) - 1) := by ring
    rwa [h4] at h3
  have hcont : ContinuousOn g (Set.Ici (1 : ℝ)) := fun z hz =>
    (hderiv z hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (1 : ℝ))) := fun z hz =>
    (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ z ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv g z := by
    intro z hz
    have hz1 : (1 : ℝ) ≤ z := interior_subset hz
    rw [(hderiv z hz1).deriv]
    have hpow : (1 : ℝ) ≤ z ^ (r - 1) := Real.one_le_rpow hz1 (by linarith)
    nlinarith
  have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont hdiff hnonneg
  have h0 : g 1 ≤ g y := hmono (Set.mem_Ici.2 (le_refl 1)) hy hy
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at h0
  dsimp only [g] at h0
  linarith

/-- Purely algebraic comparison of the normalized second derivatives for `p ≤ q ≤ 2`. -/
lemma second_deriv_antitone {p q x : ℝ}
    (hpq : p ≤ q) (hq : q ≤ 2) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 + x) ^ (q - 2) + (1 - x) ^ (q - 2) ≤ (1 + x) ^ (p - 2) + (1 - x) ^ (p - 2) := by
  set a : ℝ := 2 - q
  set b : ℝ := 2 - p
  set d : ℝ := q - p
  set u : ℝ := 1 - x
  set v : ℝ := 1 + x
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hd : 0 ≤ d := by linarith
  have hu_pos : 0 < u := by linarith
  have hu_le : u ≤ 1 := by linarith
  have hv_ge : 1 ≤ v := by linarith
  have hv_pos : 0 < v := by linarith
  have huv : v ≤ u⁻¹ := by
    rw [← one_div, le_div_iff₀ hu_pos]
    have hsq : 0 ≤ x * x := mul_self_nonneg x
    have hmul : v * u = 1 - x * x := by dsimp [u, v]; ring
    linarith
  have hvd_ge : 1 ≤ v ^ d := Real.one_le_rpow hv_ge hd
  have hvd_le : v ^ d ≤ u ^ (-d) := by
    calc v ^ d ≤ (u⁻¹) ^ d := Real.rpow_le_rpow (le_of_lt hv_pos) huv hd
      _ = (u ^ d)⁻¹ := Real.inv_rpow (le_of_lt hu_pos) d
      _ = u ^ (-d) := (Real.rpow_neg (le_of_lt hu_pos) d).symm
  have hvb_le : v ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv_ge (by linarith)
  have hua_ge : 1 ≤ u ^ (-a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu_le (by linarith)
  have hprod : v ^ (-b) * (v ^ d - 1) ≤ u ^ (-a) * (u ^ (-d) - 1) := by
    have h1 : v ^ (-b) * (v ^ d - 1) ≤ 1 * (v ^ d - 1) :=
      mul_le_mul_of_nonneg_right hvb_le (by linarith)
    have h2 : 1 * (v ^ d - 1) ≤ u ^ (-a) * (u ^ (-d) - 1) :=
      mul_le_mul hua_ge (by linarith) (by linarith) (by linarith)
    exact le_trans h1 h2
  have hv_id : v ^ (-b) * (v ^ d - 1) = v ^ (q - 2) - v ^ (p - 2) := by
    have hmul : v ^ (-b) * v ^ d = v ^ (q - 2) := by
      rw [← Real.rpow_add hv_pos]
      congr 1; dsimp [b, d]; ring
    have hpb : -b = p - 2 := by dsimp [b]; ring
    rw [mul_sub, mul_one, hmul, hpb]
  have hu_id : u ^ (-a) * (u ^ (-d) - 1) = u ^ (p - 2) - u ^ (q - 2) := by
    have hmul : u ^ (-a) * u ^ (-d) = u ^ (p - 2) := by
      rw [← Real.rpow_add hu_pos]
      congr 1; dsimp [a, d]; ring
    have hqa : -a = q - 2 := by dsimp [a]; ring
    rw [mul_sub, mul_one, hmul, hqa]
  rw [hv_id, hu_id] at hprod
  linarith

private lemma hasDerivAt_normMom {r x : ℝ} (hr : 1 < r) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (normMom r) (normMomDeriv r x) x := by
  have h1pos : (0 : ℝ) < 1 + x := by linarith
  have h2pos : (0 : ℝ) < 1 - x := by linarith
  have h1 : HasDerivAt (fun w : ℝ => (1 + w) ^ r) (1 * r * (1 + x) ^ (r - 1)) x :=
    ((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := r) (Or.inl (ne_of_gt h1pos))
  have h2 : HasDerivAt (fun w : ℝ => (1 - w) ^ r) (-1 * r * (1 - x) ^ (r - 1)) x :=
    ((hasDerivAt_id' x).const_sub (1 : ℝ)).rpow_const (p := r) (Or.inl (ne_of_gt h2pos))
  have h3 : HasDerivAt (normMom r)
      (((1 * r * (1 + x) ^ (r - 1) + -1 * r * (1 - x) ^ (r - 1)) / 2) / (r * (r - 1))) x :=
    (((h1.add h2).div_const (2 : ℝ)).sub_const (1 : ℝ)).div_const (r * (r - 1))
  have heq :
      (((1 * r * (1 + x) ^ (r - 1) + -1 * r * (1 - x) ^ (r - 1)) / 2) / (r * (r - 1))) =
        normMomDeriv r x := by
    have hr0 : r ≠ 0 := by linarith
    have hr1 : r - 1 ≠ 0 := by linarith
    unfold normMomDeriv
    field_simp [hr0, hr1]
    ring
  rwa [heq] at h3

private lemma hasDerivAt_normMomDeriv {r x : ℝ} (hr : 1 < r) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (normMomDeriv r) (normMomDeriv2 r x) x := by
  have h1pos : (0 : ℝ) < 1 + x := by linarith
  have h2pos : (0 : ℝ) < 1 - x := by linarith
  have h1 : HasDerivAt (fun w : ℝ => (1 + w) ^ (r - 1))
      (1 * (r - 1) * (1 + x) ^ (r - 1 - 1)) x :=
    ((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := r - 1) (Or.inl (ne_of_gt h1pos))
  have h2 : HasDerivAt (fun w : ℝ => (1 - w) ^ (r - 1))
      (-1 * (r - 1) * (1 - x) ^ (r - 1 - 1)) x :=
    ((hasDerivAt_id' x).const_sub (1 : ℝ)).rpow_const (p := r - 1) (Or.inl (ne_of_gt h2pos))
  have h3 : HasDerivAt (normMomDeriv r)
      (((1 * (r - 1) * (1 + x) ^ (r - 1 - 1) - -1 * (r - 1) * (1 - x) ^ (r - 1 - 1)) /
        (2 * (r - 1)))) x :=
    (h1.sub h2).div_const (2 * (r - 1))
  have heq :
      (((1 * (r - 1) * (1 + x) ^ (r - 1 - 1) - -1 * (r - 1) * (1 - x) ^ (r - 1 - 1)) /
        (2 * (r - 1)))) = normMomDeriv2 r x := by
    have hr1 : r - 1 ≠ 0 := by linarith
    have hsub2 : r - 1 - 1 = r - 2 := by ring
    unfold normMomDeriv2
    rw [hsub2]
    field_simp [hr1]
    ring
  rwa [heq] at h3

/-- Antitonicity of `(moment r x - 1) / (r * (r - 1))` in `r ∈ (1, 2]` on `[0, 1]`. -/
theorem normalized_moment_antitone {p q x : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq : q ≤ 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (moment q x - 1) / (q * (q - 1)) ≤ (moment p x - 1) / (p * (p - 1)) := by
  have hq1 : 1 < q := lt_of_lt_of_le hp hpq
  let D : ℝ → ℝ := fun z => normMom p z - normMom q z
  let D' : ℝ → ℝ := fun z => normMomDeriv p z - normMomDeriv q z
  have hD_deriv : ∀ z ∈ Set.Ico (0 : ℝ) 1, HasDerivAt D (D' z) z := fun z hz =>
    (hasDerivAt_normMom hp hz.1 hz.2).sub (hasDerivAt_normMom hq1 hz.1 hz.2)
  have hD'_deriv : ∀ z ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt D' (normMomDeriv2 p z - normMomDeriv2 q z) z := fun z hz =>
    (hasDerivAt_normMomDeriv hp hz.1 hz.2).sub (hasDerivAt_normMomDeriv hq1 hz.1 hz.2)
  have hD'_mono : MonotoneOn D' (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun z hz => (hD'_deriv z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hD'_deriv z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Set.Ico (0 : ℝ) 1 := interior_subset hz
      rw [(hD'_deriv z hz').deriv]
      dsimp only [normMomDeriv2]
      have hsec := second_deriv_antitone hpq hq hz'.1 hz'.2
      linarith
  have hD'_nonneg : ∀ z ∈ Set.Ico (0 : ℝ) 1, 0 ≤ D' z := by
    intro z hz
    have h0 : D' 0 ≤ D' z := hD'_mono ⟨le_refl 0, zero_lt_one⟩ hz hz.1
    have hD'0 : D' 0 = 0 := by simp [D', normMomDeriv]
    linarith
  have hD_cont : ContinuousOn D (Set.Icc (0 : ℝ) 1) := by
    have hcont_norm : ∀ {r : ℝ}, 1 < r → Continuous (normMom r) := by
      intro r hr
      unfold normMom moment
      have h1 : Continuous (fun z : ℝ => (1 + z) ^ r) :=
        (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith))
      have h2 : Continuous (fun z : ℝ => (1 - z) ^ r) :=
        (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith))
      exact (((h1.add h2).div_const 2).sub continuous_const).div_const _
    exact ((hcont_norm hp).sub (hcont_norm hq1)).continuousOn
  have hD_mono : MonotoneOn D (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hD_cont ?_ ?_
    · intro z hz
      rw [interior_Icc] at hz
      exact (hD_deriv z ⟨le_of_lt hz.1, hz.2⟩).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hz' : z ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt hz.1, hz.2⟩
      rw [(hD_deriv z hz').deriv]
      exact hD'_nonneg z hz'
  have h0 : D 0 ≤ D x := hD_mono ⟨le_refl 0, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  have hD0 : D 0 = 0 := by simp [D, normMom, moment]
  rw [hD0] at h0
  dsimp only [D, normMom] at h0
  linarith

/-! ### 2. One-bit erasure hypercontractivity -/

/-- Normalized one-bit erasure inequality (`1 < p ≤ q ≤ 2`, `p = 1 + t * (q - 1)`). -/
theorem one_bit_normalized {p q t x : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq : q ≤ 2) (ht : p = 1 + t * (q - 1))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + t * (moment q x - 1) ≤ (moment p x) ^ (q / p) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hanti := normalized_moment_antitone hp hpq hq hx0 hx1
  have hmul : q * (p - 1) * ((moment q x - 1) / (q * (q - 1))) ≤
      q * (p - 1) * ((moment p x - 1) / (p * (p - 1))) :=
    mul_le_mul_of_nonneg_left hanti (by positivity)
  have ht_eq : t = (p - 1) / (q - 1) := by
    have hq1_ne : q - 1 ≠ 0 := ne_of_gt hq1_pos
    field_simp [hq1_ne]
    linarith
  have hlhs : q * (p - 1) * ((moment q x - 1) / (q * (q - 1))) = t * (moment q x - 1) := by
    rw [ht_eq]
    field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]
  have hrhs : q * (p - 1) * ((moment p x - 1) / (p * (p - 1))) = (q / p) * (moment p x - 1) := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
  rw [hlhs, hrhs] at hmul
  have hbern : 1 + (q / p) * (moment p x - 1) ≤ (moment p x) ^ (q / p) :=
    bernoulli_rpow ((one_le_div hp_pos).2 hpq) (moment_ge_one (le_of_lt hp) hx0 hx1)
  linarith

/-- One-bit erasure inequality in `q`-th power form for `1 < p ≤ q ≤ 2` and `a, b ≥ 0`. -/
theorem one_bit_erasure_pow {p q t a b : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq : q ≤ 2) (ht : p = 1 + t * (q - 1))
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - t) * ((a + b) / 2) ^ q + t * ((a ^ q + b ^ q) / 2) ≤
      ((a ^ p + b ^ p) / 2) ^ (q / p) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hqp_pos : 0 < q / p := div_pos hq_pos hp_pos
  suffices hsym : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      (1 - t) * ((u + v) / 2) ^ q + t * ((u ^ q + v ^ q) / 2) ≤
        ((u ^ p + v ^ p) / 2) ^ (q / p) by
    rcases le_total b a with hba | hab
    · exact hsym a b ha hb hba
    · simpa [add_comm] using hsym b a hb ha hab
  intro u v hu hv hvu
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow (ne_of_gt hq_pos), Real.zero_rpow (ne_of_gt hp_pos),
      Real.zero_rpow (ne_of_gt hqp_pos)]
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
    set m : ℝ := (u + v) / 2
    set x : ℝ := (u - v) / (u + v)
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have hm_nonneg : 0 ≤ m := le_of_lt hm_pos
    have hx0 : 0 ≤ x := div_nonneg (by linarith) (le_of_lt huv_pos)
    have hx1 : x ≤ 1 := (div_le_one huv_pos).2 (by linarith)
    have hu_eq : u = m * (1 + x) := by
      dsimp [m, x]; field_simp [ne_of_gt huv_pos]; ring
    have hv_eq : v = m * (1 - x) := by
      dsimp [m, x]; field_simp [ne_of_gt huv_pos]; ring
    have h1x : 0 ≤ 1 + x := by linarith
    have h2x : 0 ≤ 1 - x := by linarith
    have hlhs : (1 - t) * m ^ q + t * ((u ^ q + v ^ q) / 2) =
        m ^ q * (1 + t * (moment q x - 1)) := by
      rw [hu_eq, hv_eq, Real.mul_rpow hm_nonneg h1x, Real.mul_rpow hm_nonneg h2x]
      dsimp only [moment]; ring
    have hrhs : ((u ^ p + v ^ p) / 2) ^ (q / p) = m ^ q * (moment p x) ^ (q / p) := by
      rw [hu_eq, hv_eq, Real.mul_rpow hm_nonneg h1x, Real.mul_rpow hm_nonneg h2x]
      have hfac : (m ^ p * (1 + x) ^ p + m ^ p * (1 - x) ^ p) / 2 = m ^ p * moment p x := by
        dsimp only [moment]; ring
      have hmp_nonneg : 0 ≤ m ^ p := Real.rpow_nonneg hm_nonneg p
      have hmom_nonneg : 0 ≤ moment p x := le_trans zero_le_one (moment_ge_one (le_of_lt hp) hx0 hx1)
      rw [hfac, Real.mul_rpow hmp_nonneg hmom_nonneg, ← Real.rpow_mul hm_nonneg,
        mul_div_cancel₀ q (ne_of_gt hp_pos)]
    change (1 - t) * m ^ q + t * ((u ^ q + v ^ q) / 2) ≤ ((u ^ p + v ^ p) / 2) ^ (q / p)
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left (one_bit_normalized hp hpq hq ht hx0 hx1)
      (Real.rpow_nonneg hm_nonneg q)

/-- One-bit erasure inequality in `q`-th power form for all `t ∈ [0, 1]` (including `t = 0`, `p = 1`). -/
theorem one_bit_erasure_pow_of_t {q t a b : ℝ}
    (hq1 : 1 < q) (hq2 : q ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - t) * ((a + b) / 2) ^ q + t * ((a ^ q + b ^ q) / 2) ≤
      ((a ^ (1 + t * (q - 1)) + b ^ (1 + t * (q - 1))) / 2) ^ (q / (1 + t * (q - 1))) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp [Real.rpow_one]
  · have hp : 1 < 1 + t * (q - 1) := by nlinarith
    have hpq : 1 + t * (q - 1) ≤ q := by nlinarith
    exact one_bit_erasure_pow hp hpq hq2 rfl ha hb

/-- One-bit erasure hypercontractivity inequality (4) in `L^q ≤ L^p` norm form. -/
theorem one_bit_erasure_norm {q t a b : ℝ}
    (hq1 : 1 < q) (hq2 : q ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((1 - t) * ((a + b) / 2) ^ q + t * ((a ^ q + b ^ q) / 2)) ^ (1 / q) ≤
      ((a ^ (1 + t * (q - 1)) + b ^ (1 + t * (q - 1))) / 2) ^ (1 / (1 + t * (q - 1))) := by
  set p : ℝ := 1 + t * (q - 1)
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by dsimp [p]; nlinarith
  have hpow := one_bit_erasure_pow_of_t hq1 hq2 ht0 ht1 ha hb
  have hlhs_nonneg : 0 ≤ (1 - t) * ((a + b) / 2) ^ q + t * ((a ^ q + b ^ q) / 2) := by
    have h1 : 0 ≤ ((a + b) / 2) ^ q := Real.rpow_nonneg (by linarith) q
    have h2 : 0 ≤ (a ^ q + b ^ q) / 2 := by
      have := Real.rpow_nonneg ha q
      have := Real.rpow_nonneg hb q
      linarith
    nlinarith
  have hbase_nonneg : 0 ≤ (a ^ p + b ^ p) / 2 := by
    have := Real.rpow_nonneg ha p
    have := Real.rpow_nonneg hb p
    linarith
  have hr := Real.rpow_le_rpow hlhs_nonneg hpow (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [← Real.rpow_mul hbase_nonneg] at hr
  have hexp : q / p * (1 / q) = 1 / p := by field_simp [ne_of_gt hq_pos, ne_of_gt hp_pos]
  rw [hexp] at hr
  exact hr

/-! ### 3. Two-term weighted Minkowski inequality and product-cube erasure channel -/

/-- Elementary two-term weighted Minkowski inequality for `r ≥ 1` on a finite sum. -/
theorem two_term_minkowski_rpow {ι : Type*} (s : Finset ι) (w u v : ι → ℝ) {r : ℝ}
    (hr : 1 ≤ r) (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, w i * (u i + v i) ^ r) ^ (1 / r) ≤
      (∑ i ∈ s, w i * u i ^ r) ^ (1 / r) + (∑ i ∈ s, w i * v i ^ r) ^ (1 / r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hSU_nonneg : 0 ≤ ∑ i ∈ s, w i * u i ^ r :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hu i hi) r)
  have hSV_nonneg : 0 ≤ ∑ i ∈ s, w i * v i ^ r :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hv i hi) r)
  set U : ℝ := (∑ i ∈ s, w i * u i ^ r) ^ (1 / r)
  set V : ℝ := (∑ i ∈ s, w i * v i ^ r) ^ (1 / r)
  have hU_nonneg : 0 ≤ U := Real.rpow_nonneg hSU_nonneg (1 / r)
  have hV_nonneg : 0 ≤ V := Real.rpow_nonneg hSV_nonneg (1 / r)
  by_cases hU0 : U = 0
  · have hSU0 : ∑ i ∈ s, w i * u i ^ r = 0 := by
      have hpow : U ^ r = ∑ i ∈ s, w i * u i ^ r := by
        dsimp [U]; rw [← Real.rpow_mul hSU_nonneg, one_div_mul_cancel hr_ne, Real.rpow_one]
      rw [← hpow, hU0, Real.zero_rpow hr_ne]
    have hterm : ∀ i ∈ s, w i * (u i + v i) ^ r = w i * v i ^ r := by
      intro i hi
      have hwu : w i * u i ^ r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
          mul_nonneg (hw j hj) (Real.rpow_nonneg (hu j hj) r)).1 hSU0 i hi
      rcases mul_eq_zero.1 hwu with hwi | hui
      · simp [hwi]
      · have hui0 : u i = 0 := by
          by_contra hne
          have hpos : 0 < u i := lt_of_le_of_ne (hu i hi) (Ne.symm hne)
          exact ne_of_gt (Real.rpow_pos_of_pos hpos r) hui
        simp [hui0]
    rw [Finset.sum_congr rfl hterm, hU0, zero_add]
  · by_cases hV0 : V = 0
    · have hSV0 : ∑ i ∈ s, w i * v i ^ r = 0 := by
        have hpow : V ^ r = ∑ i ∈ s, w i * v i ^ r := by
          dsimp [V]; rw [← Real.rpow_mul hSV_nonneg, one_div_mul_cancel hr_ne, Real.rpow_one]
        rw [← hpow, hV0, Real.zero_rpow hr_ne]
      have hterm : ∀ i ∈ s, w i * (u i + v i) ^ r = w i * u i ^ r := by
        intro i hi
        have hwv : w i * v i ^ r = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
            mul_nonneg (hw j hj) (Real.rpow_nonneg (hv j hj) r)).1 hSV0 i hi
        rcases mul_eq_zero.1 hwv with hwi | hvi
        · simp [hwi]
        · have hvi0 : v i = 0 := by
            by_contra hne
            have hpos : 0 < v i := lt_of_le_of_ne (hv i hi) (Ne.symm hne)
            exact ne_of_gt (Real.rpow_pos_of_pos hpos r) hvi
          simp [hvi0]
      rw [Finset.sum_congr rfl hterm, hV0, add_zero]
    · have hU_pos : 0 < U := lt_of_le_of_ne hU_nonneg (Ne.symm hU0)
      have hV_pos : 0 < V := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
      have hUV_pos : 0 < U + V := by linarith
      set α : ℝ := U / (U + V)
      set β : ℝ := V / (U + V)
      have hα_nonneg : 0 ≤ α := div_nonneg (le_of_lt hU_pos) (le_of_lt hUV_pos)
      have hβ_nonneg : 0 ≤ β := div_nonneg (le_of_lt hV_pos) (le_of_lt hUV_pos)
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [ne_of_gt hUV_pos]
      have hUr : U ^ r = ∑ i ∈ s, w i * u i ^ r := by
        dsimp [U]; rw [← Real.rpow_mul hSU_nonneg, one_div_mul_cancel hr_ne, Real.rpow_one]
      have hVr : V ^ r = ∑ i ∈ s, w i * v i ^ r := by
        dsimp [V]; rw [← Real.rpow_mul hSV_nonneg, one_div_mul_cancel hr_ne, Real.rpow_one]
      have hpt : ∀ i ∈ s,
          w i * ((u i + v i) / (U + V)) ^ r ≤
            α * (w i * (u i / U) ^ r) + β * (w i * (v i / V) ^ r) := by
        intro i hi
        have hconv := (convexOn_rpow hr).2
          (show u i / U ∈ Set.Ici (0 : ℝ) from div_nonneg (hu i hi) (le_of_lt hU_pos))
          (show v i / V ∈ Set.Ici (0 : ℝ) from div_nonneg (hv i hi) (le_of_lt hV_pos))
          hα_nonneg hβ_nonneg hαβ
        have hcomb : α • (u i / U) + β • (v i / V) = (u i + v i) / (U + V) := by
          simp only [smul_eq_mul, α, β]
          field_simp [ne_of_gt hU_pos, ne_of_gt hV_pos, ne_of_gt hUV_pos]
        rw [hcomb] at hconv
        simp only [smul_eq_mul] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv (hw i hi)
        linarith
      have hsum : ∑ i ∈ s, w i * ((u i + v i) / (U + V)) ^ r ≤ 1 := by
        calc ∑ i ∈ s, w i * ((u i + v i) / (U + V)) ^ r
            ≤ ∑ i ∈ s, (α * (w i * (u i / U) ^ r) + β * (w i * (v i / V) ^ r)) :=
              Finset.sum_le_sum hpt
          _ = α * (∑ i ∈ s, w i * (u i / U) ^ r) + β * (∑ i ∈ s, w i * (v i / V) ^ r) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = α * ((∑ i ∈ s, w i * u i ^ r) / U ^ r) +
              β * ((∑ i ∈ s, w i * v i ^ r) / V ^ r) := by
              congr 2
              · rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [Real.div_rpow (hu i hi) (le_of_lt hU_pos), mul_div_assoc]
              · rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [Real.div_rpow (hv i hi) (le_of_lt hV_pos), mul_div_assoc]
          _ = 1 := by
              rw [← hUr, ← hVr, div_self (ne_of_gt (Real.rpow_pos_of_pos hU_pos r)),
                div_self (ne_of_gt (Real.rpow_pos_of_pos hV_pos r)), mul_one, mul_one, hαβ]
      have hsum_eq : (∑ i ∈ s, w i * (u i + v i) ^ r) / (U + V) ^ r =
          ∑ i ∈ s, w i * ((u i + v i) / (U + V)) ^ r := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Real.div_rpow (by linarith [hu i hi, hv i hi]) (le_of_lt hUV_pos), mul_div_assoc]
      rw [← hsum_eq] at hsum
      have hUVr_pos : 0 < (U + V) ^ r := Real.rpow_pos_of_pos hUV_pos r
      have hbound : ∑ i ∈ s, w i * (u i + v i) ^ r ≤ (U + V) ^ r := (div_le_one hUVr_pos).1 hsum
      have hlhs_nonneg : 0 ≤ ∑ i ∈ s, w i * (u i + v i) ^ r :=
        Finset.sum_nonneg fun i hi =>
          mul_nonneg (hw i hi) (Real.rpow_nonneg (by linarith [hu i hi, hv i hi]) r)
      calc (∑ i ∈ s, w i * (u i + v i) ^ r) ^ (1 / r)
          ≤ ((U + V) ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow hlhs_nonneg hbound (by positivity)
        _ = U + V := by
            rw [← Real.rpow_mul (le_of_lt hUV_pos), mul_one_div_cancel hr_ne, Real.rpow_one]

/-- Splitting a tuple `Fin (n + 1) → α` into head `α` and tail `Fin n → α`. -/
private def finConsEquiv (α : Type*) (n : ℕ) : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨a, g⟩ => by
    ext
    · simp
    · simp [Fin.tail]
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]

private lemma sum_fin_succ_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x : Fin (n + 1) → Bool, f x =
      (∑ x' : Fin n → Bool, f (Fin.cons false x')) +
      (∑ x' : Fin n → Bool, f (Fin.cons true x')) := by
  rw [← Fintype.sum_equiv (finConsEquiv Bool n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp [finConsEquiv, add_comm]

/-- Product-cube erasure weight for mask/retained outcome `y : Fin n → Option Bool`. -/
def erasureWeight {n : ℕ} (t : ℝ) (y : Fin n → Option Bool) : ℝ :=
  ∏ i : Fin n, match y i with
    | none => 1 - t
    | some _ => t / 2

/-- Conditional expectation `K_t h` given erasure outcome `y : Fin n → Option Bool`. -/
def erasureCond : ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → (Fin n → Option Bool) → ℝ
  | 0, h, _ => h Fin.elim0
  | _ + 1, h, y =>
      match y 0 with
      | none =>
          (erasureCond (fun x' => h (Fin.cons false x')) (Fin.tail y) +
            erasureCond (fun x' => h (Fin.cons true x')) (Fin.tail y)) / 2
      | some b =>
          erasureCond (fun x' => h (Fin.cons b x')) (Fin.tail y)

lemma erasureWeight_nonneg {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (y : Fin n → Option Bool) : 0 ≤ erasureWeight t y := by
  unfold erasureWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases y i <;> linarith

lemma erasureCond_nonneg : ∀ {n : ℕ} {h : (Fin n → Bool) → ℝ},
    (∀ x, 0 ≤ h x) → ∀ y, 0 ≤ erasureCond h y
  | 0, _, hh, _ => hh Fin.elim0
  | _ + 1, h, hh, y => by
      dsimp only [erasureCond]
      cases y 0 with
      | none =>
          have h0 := erasureCond_nonneg (fun x' => hh (Fin.cons false x')) (Fin.tail y)
          have h1 := erasureCond_nonneg (fun x' => hh (Fin.cons true x')) (Fin.tail y)
          linarith
      | some b =>
          exact erasureCond_nonneg (fun x' => hh (Fin.cons b x')) (Fin.tail y)

/-- Compatibility of an input `x : Fin n → Bool` with an erasure output `y : Fin n → Option Bool`. -/
def compatible {n : ℕ} (y : Fin n → Option Bool) (x : Fin n → Bool) : Prop :=
  ∀ (i : Fin n) (b : Bool), y i = some b → x i = b

instance {n : ℕ} (y : Fin n → Option Bool) (x : Fin n → Bool) : Decidable (compatible y x) := by
  unfold compatible
  infer_instance

/-- Number of erased coordinates in `y`. -/
def erasedCount {n : ℕ} (y : Fin n → Option Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => y i = none).card

/-- `erasureCond h y` equals the exact uniform average of `h` over all inputs compatible with `y`. -/
theorem erasureCond_eq_avg : ∀ {n : ℕ} (h : (Fin n → Bool) → ℝ) (y : Fin n → Option Bool),
    erasureCond h y =
      (∑ x ∈ Finset.univ.filter (compatible y), h x) / (2 : ℝ) ^ (erasedCount y)
  | 0, h, y => by
      have hcard : erasedCount y = 0 := by simp [erasedCount]
      have hfilt : (Finset.univ.filter (compatible y) : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; exact Subsingleton.elim x Fin.elim0
        · intro _ i; exact Fin.elim0 i
      rw [hcard, hfilt, pow_zero, div_one, Finset.sum_singleton]
      rfl
  | n + 1, h, y => by
      have hcomp_iff : ∀ (b : Bool) (x' : Fin n → Bool),
          compatible y (Fin.cons b x') ↔
            (∀ b0 : Bool, y 0 = some b0 → b = b0) ∧ compatible (Fin.tail y) x' := by
        intro b x'
        constructor
        · intro hc
          refine ⟨fun b0 h0 => by simpa using hc 0 b0 h0, fun i b0 hi => ?_⟩
          simpa [Fin.tail] using hc i.succ b0 hi
        · rintro ⟨h0, htail⟩ i b0 hi
          refine Fin.cases ?_ ?_ i hi
          · intro h0'; simpa using h0 b0 h0'
          · intro j hj; simpa [Fin.tail] using htail j b0 hj
      have hcard_sum : ∀ {m : ℕ} (z : Fin m → Option Bool),
          erasedCount z = ∑ i : Fin m, if z i = none then 1 else 0 := by
        intro m z
        simp [erasedCount, Finset.sum_boole]
      have herased : erasedCount y =
          (match y 0 with | none => 1 | some _ => 0) + erasedCount (Fin.tail y) := by
        rw [hcard_sum y, hcard_sum (Fin.tail y), Fin.sum_univ_succ]
        cases y 0 <;> simp only [↓reduceIte, reduceCtorEq, Fin.tail] <;> rfl
      cases hy0 : y 0 with
      | none =>
          dsimp only [erasureCond]
          rw [hy0]
          dsimp only
          rw [erasureCond_eq_avg (fun x' => h (Fin.cons false x')) (Fin.tail y),
            erasureCond_eq_avg (fun x' => h (Fin.cons true x')) (Fin.tail y)]
          have hsum_eq : ∑ x ∈ Finset.univ.filter (compatible y), h x =
              (∑ x' ∈ Finset.univ.filter (compatible (Fin.tail y)), h (Fin.cons false x')) +
              (∑ x' ∈ Finset.univ.filter (compatible (Fin.tail y)), h (Fin.cons true x')) := by
            simp only [Finset.sum_filter]
            rw [sum_fin_succ_bool]
            congr 1 <;> refine Finset.sum_congr rfl fun x' _ => ?_ <;>
              simp [hcomp_iff, hy0]
          rw [hsum_eq, herased, hy0, pow_add, pow_one]
          ring
      | some b =>
          dsimp only [erasureCond]
          rw [hy0]
          dsimp only
          rw [erasureCond_eq_avg (fun x' => h (Fin.cons b x')) (Fin.tail y)]
          have hsum_eq : ∑ x ∈ Finset.univ.filter (compatible y), h x =
              ∑ x' ∈ Finset.univ.filter (compatible (Fin.tail y)), h (Fin.cons b x') := by
            simp only [Finset.sum_filter]
            rw [sum_fin_succ_bool]
            cases b with
            | false =>
                have hzero : ∑ x' : Fin n → Bool,
                    (if compatible y (Fin.cons true x') then h (Fin.cons true x') else 0) = 0 :=
                  Finset.sum_eq_zero fun x' _ => by simp [hcomp_iff, hy0]
                rw [hzero, add_zero]
                refine Finset.sum_congr rfl fun x' _ => by simp [hcomp_iff, hy0]
            | true =>
                have hzero : ∑ x' : Fin n → Bool,
                    (if compatible y (Fin.cons false x') then h (Fin.cons false x') else 0) = 0 :=
                  Finset.sum_eq_zero fun x' _ => by simp [hcomp_iff, hy0]
                rw [hzero, zero_add]
                refine Finset.sum_congr rfl fun x' _ => by simp [hcomp_iff, hy0]
          rw [hsum_eq, herased, hy0, zero_add]

/-- Product-cube erasure hypercontractivity (4) in `q`-th power form on `Fin n → Bool`. -/
theorem erasure_cube_pow : ∀ {n : ℕ} {q t : ℝ} {h : (Fin n → Bool) → ℝ},
    1 < q → q ≤ 2 → 0 ≤ t → t ≤ 1 → (∀ x, 0 ≤ h x) →
    ∑ y : Fin n → Option Bool, erasureWeight t y * (erasureCond h y) ^ q ≤
      ((∑ x : Fin n → Bool, h x ^ (1 + t * (q - 1))) / (2 : ℝ) ^ n) ^
        (q / (1 + t * (q - 1)))
  | 0, q, t, h, hq1, _, _, _, hh => by
      set p : ℝ := 1 + t * (q - 1)
      have hp_pos : 0 < p := by dsimp [p]; nlinarith
      have hsum_y : ∑ y : Fin 0 → Option Bool, erasureWeight t y * (erasureCond h y) ^ q =
          (h Fin.elim0) ^ q := by
        simp [erasureWeight, erasureCond]
      have hsum_x : (∑ x : Fin 0 → Bool, h x ^ p) / (2 : ℝ) ^ 0 = (h Fin.elim0) ^ p := by
        simp only [Fintype.sum_unique, pow_zero, div_one]
        congr 2
      rw [hsum_y, hsum_x, ← Real.rpow_mul (hh Fin.elim0), mul_div_cancel₀ q (ne_of_gt hp_pos)]
  | n + 1, q, t, h, hq1, hq2, ht0, ht1, hh => by
      set p : ℝ := 1 + t * (q - 1)
      have hp_pos : 0 < p := by dsimp [p]; nlinarith
      have hq_pos : 0 < q := by linarith
      have hpq : p ≤ q := by dsimp [p]; nlinarith
      have hr : 1 ≤ q / p := (one_le_div hp_pos).2 hpq
      have hr_pos : 0 < q / p := div_pos hq_pos hp_pos
      let h0 : (Fin n → Bool) → ℝ := fun x' => h (Fin.cons false x')
      let h1 : (Fin n → Bool) → ℝ := fun x' => h (Fin.cons true x')
      let A : (Fin n → Option Bool) → ℝ := fun y' => erasureCond h0 y'
      let B : (Fin n → Option Bool) → ℝ := fun y' => erasureCond h1 y'
      have hh0 : ∀ x', 0 ≤ h0 x' := fun x' => hh (Fin.cons false x')
      have hh1 : ∀ x', 0 ≤ h1 x' := fun x' => hh (Fin.cons true x')
      have hA_nonneg : ∀ y', 0 ≤ A y' := erasureCond_nonneg hh0
      have hB_nonneg : ∀ y', 0 ≤ B y' := erasureCond_nonneg hh1
      -- Step 1: split sum over `Fin (n + 1) → Option Bool` into head `y 0` and tail `y'`
      have hsplit_y :
          ∑ y : Fin (n + 1) → Option Bool, erasureWeight t y * (erasureCond h y) ^ q =
            ∑ y' : Fin n → Option Bool, erasureWeight t y' *
              ((1 - t) * ((A y' + B y') / 2) ^ q + t * ((A y' ^ q + B y' ^ q) / 2)) := by
        rw [← Fintype.sum_equiv (finConsEquiv (Option Bool) n) _ _ (fun _ => rfl),
          Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun y' _ => ?_
        have hwt : ∀ o : Option Bool,
            erasureWeight t (Fin.cons o y') =
              (match o with | none => 1 - t | some _ => t / 2) * erasureWeight t y' := by
          intro o
          unfold erasureWeight
          rw [Fin.prod_univ_succ]
          simp
        have hcond : ∀ o : Option Bool,
            erasureCond h (Fin.cons o y') =
              match o with
              | none => (A y' + B y') / 2
              | some false => A y'
              | some true => B y' := by
          intro o
          dsimp only [erasureCond]
          simp only [Fin.cons_zero, Fin.tail_cons]
          cases o with
          | none => rfl
          | some b => cases b <;> rfl
        have hopt : ∀ f : Option Bool → ℝ,
            ∑ o : Option Bool, f o = f none + f (some false) + f (some true) := by
          intro f
          rw [Fintype.sum_option, Fintype.sum_bool]
          ring
        rw [hopt]
        simp only [finConsEquiv, Equiv.coe_fn_mk, hwt, hcond]
        ring
      -- Step 2: apply one-bit erasure inequality inside the sum over `y'`
      have hstep1 :
          ∑ y' : Fin n → Option Bool, erasureWeight t y' *
              ((1 - t) * ((A y' + B y') / 2) ^ q + t * ((A y' ^ q + B y' ^ q) / 2)) ≤
            ∑ y' : Fin n → Option Bool, erasureWeight t y' *
              ((A y' ^ p + B y' ^ p) / 2) ^ (q / p) := by
        refine Finset.sum_le_sum fun y' _ => ?_
        exact mul_le_mul_of_nonneg_left
          (one_bit_erasure_pow_of_t hq1 hq2 ht0 ht1 (hA_nonneg y') (hB_nonneg y'))
          (erasureWeight_nonneg ht0 ht1 y')
      -- Step 3: two-term weighted Minkowski inequality for `r = q / p ≥ 1`
      let u : (Fin n → Option Bool) → ℝ := fun y' => A y' ^ p / 2
      let v : (Fin n → Option Bool) → ℝ := fun y' => B y' ^ p / 2
      have hu_nonneg : ∀ y' ∈ (Finset.univ : Finset (Fin n → Option Bool)), 0 ≤ u y' :=
        fun y' _ => div_nonneg (Real.rpow_nonneg (hA_nonneg y') p) (by norm_num)
      have hv_nonneg : ∀ y' ∈ (Finset.univ : Finset (Fin n → Option Bool)), 0 ≤ v y' :=
        fun y' _ => div_nonneg (Real.rpow_nonneg (hB_nonneg y') p) (by norm_num)
      have hmink := two_term_minkowski_rpow Finset.univ (erasureWeight t) u v hr
        (fun y' _ => erasureWeight_nonneg ht0 ht1 y') hu_nonneg hv_nonneg
      have hrew_uv : ∀ y', u y' + v y' = (A y' ^ p + B y' ^ p) / 2 := fun y' => by
        dsimp [u, v]; ring
      have hrew_u : ∀ y', u y' ^ (q / p) = A y' ^ q / (2 : ℝ) ^ (q / p) := fun y' => by
        dsimp [u]
        rw [Real.div_rpow (Real.rpow_nonneg (hA_nonneg y') p) (by norm_num),
          ← Real.rpow_mul (hA_nonneg y'), mul_div_cancel₀ q (ne_of_gt hp_pos)]
      have hrew_v : ∀ y', v y' ^ (q / p) = B y' ^ q / (2 : ℝ) ^ (q / p) := fun y' => by
        dsimp [v]
        rw [Real.div_rpow (Real.rpow_nonneg (hB_nonneg y') p) (by norm_num),
          ← Real.rpow_mul (hB_nonneg y'), mul_div_cancel₀ q (ne_of_gt hp_pos)]
      have hS_u : (∑ y' : Fin n → Option Bool, erasureWeight t y' * u y' ^ (q / p)) ^ (1 / (q / p)) =
          (∑ y' : Fin n → Option Bool, erasureWeight t y' * A y' ^ q) ^ (p / q) / 2 := by
        have h1 : ∑ y' : Fin n → Option Bool, erasureWeight t y' * u y' ^ (q / p) =
            (∑ y' : Fin n → Option Bool, erasureWeight t y' * A y' ^ q) / (2 : ℝ) ^ (q / p) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y' _ => by rw [hrew_u, mul_div_assoc]
        have hSA : 0 ≤ ∑ y' : Fin n → Option Bool, erasureWeight t y' * A y' ^ q :=
          Finset.sum_nonneg fun y' _ =>
            mul_nonneg (erasureWeight_nonneg ht0 ht1 y') (Real.rpow_nonneg (hA_nonneg y') q)
        rw [h1, Real.div_rpow hSA (Real.rpow_nonneg (by norm_num) (q / p)),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one, one_div_div]
      have hS_v : (∑ y' : Fin n → Option Bool, erasureWeight t y' * v y' ^ (q / p)) ^ (1 / (q / p)) =
          (∑ y' : Fin n → Option Bool, erasureWeight t y' * B y' ^ q) ^ (p / q) / 2 := by
        have h1 : ∑ y' : Fin n → Option Bool, erasureWeight t y' * v y' ^ (q / p) =
            (∑ y' : Fin n → Option Bool, erasureWeight t y' * B y' ^ q) / (2 : ℝ) ^ (q / p) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y' _ => by rw [hrew_v, mul_div_assoc]
        have hSB : 0 ≤ ∑ y' : Fin n → Option Bool, erasureWeight t y' * B y' ^ q :=
          Finset.sum_nonneg fun y' _ =>
            mul_nonneg (erasureWeight_nonneg ht0 ht1 y') (Real.rpow_nonneg (hB_nonneg y') q)
        rw [h1, Real.div_rpow hSB (Real.rpow_nonneg (by norm_num) (q / p)),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one, one_div_div]
      -- Step 4: apply induction hypothesis to `h0` and `h1`
      have hih0 := erasure_cube_pow hq1 hq2 ht0 ht1 hh0
      have hih1 := erasure_cube_pow hq1 hq2 ht0 ht1 hh1
      have hSA_nonneg : 0 ≤ ∑ y' : Fin n → Option Bool, erasureWeight t y' * A y' ^ q :=
        Finset.sum_nonneg fun y' _ =>
          mul_nonneg (erasureWeight_nonneg ht0 ht1 y') (Real.rpow_nonneg (hA_nonneg y') q)
      have hSB_nonneg : 0 ≤ ∑ y' : Fin n → Option Bool, erasureWeight t y' * B y' ^ q :=
        Finset.sum_nonneg fun y' _ =>
          mul_nonneg (erasureWeight_nonneg ht0 ht1 y') (Real.rpow_nonneg (hB_nonneg y') q)
      have hM0_nonneg : 0 ≤ (∑ x' : Fin n → Bool, h0 x' ^ p) / (2 : ℝ) ^ n :=
        div_nonneg (Finset.sum_nonneg fun x' _ => Real.rpow_nonneg (hh0 x') p) (by positivity)
      have hM1_nonneg : 0 ≤ (∑ x' : Fin n → Bool, h1 x' ^ p) / (2 : ℝ) ^ n :=
        div_nonneg (Finset.sum_nonneg fun x' _ => Real.rpow_nonneg (hh1 x') p) (by positivity)
      have hih0' : (∑ y' : Fin n → Option Bool, erasureWeight t y' * A y' ^ q) ^ (p / q) ≤
          (∑ x' : Fin n → Bool, h0 x' ^ p) / (2 : ℝ) ^ n := by
        have h := Real.rpow_le_rpow hSA_nonneg hih0 (div_nonneg (le_of_lt hp_pos) (le_of_lt hq_pos))
        rw [← Real.rpow_mul hM0_nonneg, div_mul_div_cancel₀ (ne_of_gt hp_pos),
          div_self (ne_of_gt hq_pos), Real.rpow_one] at h
        exact h
      have hih1' : (∑ y' : Fin n → Option Bool, erasureWeight t y' * B y' ^ q) ^ (p / q) ≤
          (∑ x' : Fin n → Bool, h1 x' ^ p) / (2 : ℝ) ^ n := by
        have h := Real.rpow_le_rpow hSB_nonneg hih1 (div_nonneg (le_of_lt hp_pos) (le_of_lt hq_pos))
        rw [← Real.rpow_mul hM1_nonneg, div_mul_div_cancel₀ (ne_of_gt hp_pos),
          div_self (ne_of_gt hq_pos), Real.rpow_one] at h
        exact h
      -- Step 5: reassemble the `(n + 1)`-cube average and raise to power `q / p`
      have havg_eq : ((∑ x' : Fin n → Bool, h0 x' ^ p) / (2 : ℝ) ^ n) / 2 +
          ((∑ x' : Fin n → Bool, h1 x' ^ p) / (2 : ℝ) ^ n) / 2 =
          (∑ x : Fin (n + 1) → Bool, h x ^ p) / (2 : ℝ) ^ (n + 1) := by
        have hsplit_x : ∑ x : Fin (n + 1) → Bool, h x ^ p =
            (∑ x' : Fin n → Bool, h0 x' ^ p) + (∑ x' : Fin n → Bool, h1 x' ^ p) :=
          sum_fin_succ_bool (fun x => h x ^ p)
        rw [hsplit_x, pow_succ]
        ring
      have hmid_nonneg :
          0 ≤ ∑ y' : Fin n → Option Bool, erasureWeight t y' * (u y' + v y') ^ (q / p) :=
        Finset.sum_nonneg fun y' _ =>
          mul_nonneg (erasureWeight_nonneg ht0 ht1 y')
            (Real.rpow_nonneg
              (add_nonneg (hu_nonneg y' (Finset.mem_univ y'))
                (hv_nonneg y' (Finset.mem_univ y'))) (q / p))
      have hchain : (∑ y' : Fin n → Option Bool, erasureWeight t y' * (u y' + v y') ^ (q / p)) ^
            (1 / (q / p)) ≤
          (∑ x : Fin (n + 1) → Bool, h x ^ p) / (2 : ℝ) ^ (n + 1) := by
        calc (∑ y' : Fin n → Option Bool, erasureWeight t y' * (u y' + v y') ^ (q / p)) ^
              (1 / (q / p))
            ≤ (∑ y' : Fin n → Option Bool, erasureWeight t y' * u y' ^ (q / p)) ^ (1 / (q / p)) +
              (∑ y' : Fin n → Option Bool, erasureWeight t y' * v y' ^ (q / p)) ^ (1 / (q / p)) :=
              hmink
          _ = (∑ y' : Fin n → Option Bool, erasureWeight t y' * A y' ^ q) ^ (p / q) / 2 +
              (∑ y' : Fin n → Option Bool, erasureWeight t y' * B y' ^ q) ^ (p / q) / 2 := by
              rw [hS_u, hS_v]
          _ ≤ ((∑ x' : Fin n → Bool, h0 x' ^ p) / (2 : ℝ) ^ n) / 2 +
              ((∑ x' : Fin n → Bool, h1 x' ^ p) / (2 : ℝ) ^ n) / 2 := by linarith
          _ = (∑ x : Fin (n + 1) → Bool, h x ^ p) / (2 : ℝ) ^ (n + 1) := havg_eq
      have hpow_back := Real.rpow_le_rpow
        (Real.rpow_nonneg hmid_nonneg (1 / (q / p))) hchain (le_of_lt hr_pos)
      rw [← Real.rpow_mul hmid_nonneg, one_div_mul_cancel (ne_of_gt hr_pos),
        Real.rpow_one] at hpow_back
      have hrew_sum : ∑ y' : Fin n → Option Bool,
          erasureWeight t y' * ((A y' ^ p + B y' ^ p) / 2) ^ (q / p) =
          ∑ y' : Fin n → Option Bool, erasureWeight t y' * (u y' + v y') ^ (q / p) :=
        Finset.sum_congr rfl fun y' _ => by rw [hrew_uv]
      rw [hsplit_y]
      exact le_trans hstep1 (hrew_sum ▸ hpow_back)

/-- Product-cube erasure hypercontractivity (4) in `L^q ≤ L^p` norm form on `Fin n → Bool`. -/
theorem erasure_cube_norm {n : ℕ} {q t : ℝ} {h : (Fin n → Bool) → ℝ}
    (hq1 : 1 < q) (hq2 : q ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hh : ∀ x, 0 ≤ h x) :
    (∑ y : Fin n → Option Bool, erasureWeight t y * (erasureCond h y) ^ q) ^ (1 / q) ≤
      ((∑ x : Fin n → Bool, h x ^ (1 + t * (q - 1))) / (2 : ℝ) ^ n) ^
        (1 / (1 + t * (q - 1))) := by
  set p : ℝ := 1 + t * (q - 1)
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by dsimp [p]; nlinarith
  have hpow := erasure_cube_pow hq1 hq2 ht0 ht1 hh
  have hlhs_nonneg : 0 ≤ ∑ y : Fin n → Option Bool, erasureWeight t y * (erasureCond h y) ^ q :=
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (erasureWeight_nonneg ht0 ht1 y) (Real.rpow_nonneg (erasureCond_nonneg hh y) q)
  have hbase_nonneg : 0 ≤ (∑ x : Fin n → Bool, h x ^ p) / (2 : ℝ) ^ n :=
    div_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hh x) p) (by positivity)
  have hr := Real.rpow_le_rpow hlhs_nonneg hpow (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [← Real.rpow_mul hbase_nonneg] at hr
  have hexp : q / p * (1 / q) = 1 / p := by field_simp [ne_of_gt hq_pos, ne_of_gt hp_pos]
  rw [hexp] at hr
  exact hr

end P358.Erasure

end
