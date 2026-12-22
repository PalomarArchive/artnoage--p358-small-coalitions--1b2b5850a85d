module

public import Mathlib

@[expose] public section


/-!
A finite entropy comparison for a data-dependent choice from a list.
This proves the abstract comparison in SparseCoalitions.md (11) once the
uniform-slice moment and product-measure test bounds have been established.
No independence between the selected index and the atom is assumed.
-/

noncomputable section
namespace P358.SparseEntropy
open Real Finset

variable {X R : Type*} [Fintype X] [Fintype R]

/-- A zero weight contributes zero, including when both weights vanish. -/
def kl (P Q : X → ℝ) : ℝ := ∑ x, P x * log (P x / Q x)

/-- A finite form of the entropy variational inequality. -/
theorem entropy_test {P Q W : X → ℝ} {M : ℝ}
    (hp : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (hq : ∀ x, 0 ≤ Q x) (hw : ∀ x, 0 ≤ W x)
    (hs : ∀ x, 0 < P x → 0 < Q x ∧ 0 < W x)
    (hm : 0 < M) (hb : ∑ x, Q x * W x ≤ M) :
    ∑ x, P x * log (W x) ≤ kl P Q + log M := by
  have point (x : X) :
      P x * log (W x) ≤ P x * log (P x / Q x) + P x * log M +
        (Q x * W x / M - P x) := by
    rcases (hp x).eq_or_lt with hx | hx
    · simp only [← hx, zero_mul, sub_zero, zero_add]
      exact div_nonneg (mul_nonneg (hq x) (hw x)) hm.le
    obtain ⟨hq0,hw0⟩ := hs x hx
    have hh := log_le_sub_one_of_pos
      (show 0 < W x / (P x / Q x) / M by positivity)
    rw [log_div (by positivity) hm.ne',log_div hw0.ne' (by positivity)] at hh
    have he : P x * (W x / (P x / Q x) / M) = Q x * W x / M := by
      field_simp
    linarith only [mul_le_mul_of_nonneg_left hh hx.le, he]
  have hsum := sum_le_sum (s := univ) (fun x _ ↦ point x)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, h1, one_mul, sum_sub_distrib,
    ← sum_div, h1] at hsum
  unfold kl
  linarith only [hsum, (div_le_one hm).mpr hb]

/-- Comparison for a label chosen from a list. The mass bound on all
tests can use different available labels on different observations. -/
theorem adaptive_label {P Q G cost : X → ℝ} {M a : ℝ} (test : R → X → ℝ)
    (label : X → R) (hp : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (hq : ∀ x, 0 ≤ Q x) (hs : ∀ x, 0 < P x → 0 < Q x ∧ 0 < G x)
    (hg : ∀ x, 0 ≤ G x) (ht : ∀ r x, 0 ≤ test r x)
    (he : ∀ x, 0 < P x → test (label x) x = exp ((-log (G x) - cost x) / 2))
    (hm : 0 < M) (htot : ∑ r, ∑ x, Q x * test r x ≤ M)
    (hmean : ∑ x, P x * G x ≤ M * exp (-a)) :
    a ≤ 3 * log M + 2 * kl P Q + ∑ x, P x * cost x := by
  let W (x : X) := test (label x) x
  have hw (x : X) : 0 ≤ W x := ht _ _
  have hs' (x : X) (hx : 0 < P x) : 0 < Q x ∧ 0 < W x := by
    refine ⟨(hs x hx).1, ?_⟩
    rw [show W x = _ from he x hx]
    exact exp_pos _
  have hb : ∑ x, Q x * W x ≤ M := by
    rw [sum_comm] at htot
    refine le_trans (sum_le_sum (fun x _ ↦ ?_)) htot
    exact single_le_sum (f := fun r ↦ Q x * test r x)
      (fun r _ ↦ mul_nonneg (hq x) (ht r x)) (mem_univ (label x))
  have hu := entropy_test hp h1 hq hw hs' hm hb
  have hlo := entropy_test hp h1 hp hg (fun x hx ↦ ⟨hx, (hs x hx).2⟩)
    (mul_pos hm (exp_pos _)) hmean
  have hk : kl P P = 0 := by
    unfold kl
    refine sum_eq_zero fun x _ ↦ ?_
    by_cases hz : P x = 0
    · simp [hz]
    simp [hz]
  rw [hk, log_mul hm.ne' (exp_pos _).ne', log_exp] at hlo
  have hid : 2 * ∑ x, P x * log (W x) =
      -(∑ x, P x * log (G x)) - ∑ x, P x * cost x := by
    rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rcases (hp x).eq_or_lt with hx | hx
    · simp [← hx]
    rw [show W x = _ from he x hx, log_exp]
    ring
  linarith only [hu, hlo, hid]

/-- Change from the reference law Q to U, using a collision bound.
In (13), Q is the product of the one-vote marginals on the omitted bits. -/
theorem compare_kl {P Q U : X → ℝ} {M : ℝ} (hp : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (hq : ∀ x, 0 ≤ Q x) (hu : ∀ x, 0 < U x)
    (hs : ∀ x, 0 < P x → 0 < Q x) (hm : 0 < M) (hb : ∑ x, Q x ^ 2 / U x ≤ M) :
    kl P U ≤ 2 * kl P Q + log M := by
  let W (x : X) := Q x / U x
  have hw (x : X) : 0 ≤ W x := div_nonneg (hq x) (hu x).le
  have hsup (x : X) (hx : 0 < P x) : 0 < Q x ∧ 0 < W x :=
    ⟨hs x hx, div_pos (hs x hx) (hu x)⟩
  have hmass : ∑ x, Q x * W x ≤ M := by
    simpa only [W, ← mul_div_assoc, sq] using hb
  have he : kl P U = kl P Q + ∑ x, P x * log (W x) := by
    unfold kl
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rcases (hp x).eq_or_lt with hx | hx
    · simp [← hx]
    have hq0 := hs x hx
    rw [log_div hx.ne' (hu x).ne', log_div hx.ne' hq0.ne',
      show log (W x) = _ from log_div hq0.ne' (hu x).ne']
    ring
  linarith only [he, entropy_test hp h1 hq hw hsup hm hmass]

/-- On a slice of uniform mass z > 0 the tilted indicator has expectation
at most one under Q. This provides the individual tests for adaptive_label. -/
theorem slice_test {Q U : X → ℝ} {c : ℝ} (E : Finset X)
    (hu : ∀ x, 0 < U x) (hz : 0 < ∑ x ∈ E, U x)
    (hb : ∑ x, Q x ^ 2 / U x ≤ exp c) :
    ∑ x ∈ E, Q x * exp ((-log (∑ z ∈ E, U z) - c) / 2) ≤ 1 := by
  let z := ∑ x ∈ E, U x
  have hcs : (∑ x ∈ E, Q x) ^ 2 ≤ z * ∑ x ∈ E, Q x ^ 2 / U x := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul E (fun x _ ↦ (hu x).le)
      (fun x _ ↦ div_nonneg (sq_nonneg _) (hu x).le) ?_
    intro x _
    rw [mul_div_cancel₀ _ (hu x).ne']
  have hc : (∑ x ∈ E, Q x) ^ 2 ≤ z * exp c := by
    apply hcs.trans
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun x _ _ ↦ div_nonneg (sq_nonneg _) (hu x).le)).trans hb) hz.le
  have hpow : exp ((log z + c) / 2) ^ 2 = z * exp c := by
    rw [sq, ← exp_add, add_halves, exp_add, exp_log hz]
  rw [← sum_mul]
  have hlt : ∑ x ∈ E, Q x ≤ exp ((log z + c) / 2) :=
    le_of_sq_le_sq (hc.trans_eq hpow.symm) (exp_pos _).le
  change (∑ x ∈ E, Q x) * exp ((-log z - c) / 2) ≤ 1
  apply (mul_le_mul_of_nonneg_right hlt (exp_pos _).le).trans
  rw [← exp_add, show (log z + c) / 2 + (-log z - c) / 2 = 0 by ring, exp_zero]

end P358.SparseEntropy
end
