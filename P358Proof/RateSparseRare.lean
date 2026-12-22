module

public import P358Proof.RateSparseRareCore
public import P358Proof.RateSparseErasure

@[expose] public section


/-!
# Probability of sharing a rare label

This is the erasure estimate (14) of SparseCoalitions.md at a dyadic scale.
The exponent uses the upper bound on the mass among winners, retaining the
full factor exp D in the final square root.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset Real Rare
open scoped Classical

variable {n : ℕ} {P : V n → Prop} {A : V n → Finset (Fin n)}
variable {C : Atom n → Finset (Fin n)} {τ : ℝ} {K : ℕ}

private lemma rare_power {h v u : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (hv : 0 ≤ v) (hu : v ≤ u) :
    v ^ ((2:ℝ)/(2-h)) ≤ u ^ (h/(2-h)) * v := by
  have hd : 0 < 2-h := by linarith
  have he : (2:ℝ)/(2-h) = h/(2-h) + 1 := by field_simp; ring
  have ha := div_nonneg hh hd.le
  rw [he, Real.rpow_add_of_nonneg hv ha zero_le_one, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv hu ha) hv

private lemma rare_erase (P : V n → Prop) (hA : ∀ x, (A x).card ≤ K)
    (hτ : 0 < τ) (j k : ℕ) :
    ∑ r, ∑ z, coinWeight (j+1) z * (sliceG (source (wins P) A τ k r) ∅ z)^2 ≤
      (τ^k)^(((1/2:ℝ)^(j+1))/(2-(1/2:ℝ)^(j+1))) * (((K:ℝ)+1)^k * prob P) := by
  let h := (1/2:ℝ)^(j+1)
  let a := h/(2-h)
  let g := source (wins P) A τ k
  have hm (r) : (g r).card / (2:ℝ)^n ≤ τ^k := by
    calc
      _ ≤ τ^k * ((wins P).card:ℝ) / 2^n :=
        div_le_div_of_nonneg_right (source_small (wins P) A hτ k r) (by positivity)
      _ ≤ τ^k := by
        rw [mul_div_assoc, ← prob_wins]
        exact mul_le_of_le_one_right (by positivity) (prob_le _)
  have he (r) : ∑ z, coinWeight (j+1) z * (sliceG (g r) ∅ z)^2 ≤
      (τ^k)^a * ((g r).card / (2:ℝ)^n) := by
    have hh : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine le_trans ?_ (rare_power (by unfold h; positivity) hh (by positivity) (hm r))
    simpa only [coinWeight, sliceG, sdiff_empty] using empty_group_erasure_sq j (g r)
  refine (sum_le_sum fun r _ ↦ he r).trans ?_
  rw [← mul_sum, ← sum_div, prob_wins, ← mul_div_assoc (((K:ℝ)+1)^k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_right (source_mass (wins P) hA τ k) (by positivity)

private lemma rare_sqrt {μ m u x : ℝ} (hμ : 0 < μ) (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hx : (μ * x)^2 ≤ u * (m * μ) * m) :
    x ≤ m * √(u * exp (log (1/μ))) := by
  apply (mul_le_mul_iff_right₀ hμ).mp
  apply le_of_sq_le_sq _ (by positivity)
  refine hx.trans_eq ?_
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), exp_log (by positivity)]
  field_simp

/-- Two lists of size at most K can share a label of relative mass at most τ^k
only within this probability bound. The observation list must ignore the hidden votes. -/
theorem rareCommon_le (hp : 0 < prob P) (hA : ∀ x, (A x).card ≤ K)
    (hC : ∀ z, (C z).card ≤ K)
    (hvis : ∀ s x y, (∀ i ∉ s, x i = y i) → C (s,x) = C (s,y))
    (hτ : 0 < τ) (j k : ℕ) :
    ∑ z, joint (wins P) (j+1) z * (if rareCommon (wins P) A C τ k z then (1:ℝ) else 0) ≤
      ((K:ℝ)+1)^k * √((τ^k)^(((1/2:ℝ)^(j+1))/(2-(1/2:ℝ)^(j+1))) *
        exp (log (1 / prob P))) := by
  have hm := mixed (wins_nonempty hp) A hvis τ (j+1) k
  rw [← prob_wins] at hm
  let g (r : Finset (Fin n)) := sliceG (source (wins P) A τ k r) ∅
  have hc := cauchy (j+1) g (seen C k)
  apply rare_sqrt hp (by positivity) (by positivity)
  refine (pow_le_pow_left₀ (mul_nonneg hp.le ?_) hm 2).trans (hc.trans ?_)
  · refine sum_nonneg fun z _ ↦ mul_nonneg (joint_nonneg _ _ z) ?_
    split <;> norm_num
  · exact mul_le_mul (rare_erase P hA hτ j k) (seen_sq hC (j+1) k)
      (sum_nonneg fun _ _ ↦ sum_nonneg fun z _ ↦ mul_nonneg (coin_nonneg _ z) (sq_nonneg _))
      (by positivity)

end P358.SparseDyadic
end
