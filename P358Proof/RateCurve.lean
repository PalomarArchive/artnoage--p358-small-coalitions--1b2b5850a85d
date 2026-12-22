module

public import Mathlib

@[expose] public section


/-! Compare the logarithmic derivative of acceptance as the probability of a no
vote varies. For disjoint equal OR blocks the comparison holds with equality. -/
noncomputable section
namespace P358.Rate
open Real Set Finset

/-- A sufficient differential inequality, with the same constant at every bias. -/
theorem curve_comparison {A : ℝ → ℝ} {a w N : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hw : 0 < w) (h0 : A 0 = 1) (hc : ContinuousOn A (Icc 0 a))
    (hpos : ∀ p ∈ Icc 0 a, 0 < A p)
    (hd : ∀ p ∈ Ioo 0 a, ∃ d : ℝ, HasDerivAt A d p ∧
       -p * d * (1 - p^w) ≤ N * (A p) * p^w) :
    log (1 / A a) * w ≤ N * (-log (1 - a^w)) := by
  let F : ℝ → ℝ := fun p ↦ w * log (A p) - N * log (1 - p^w)
  have he (p : ℝ) (hp : p ∈ Icc 0 a) : 0 < 1 - p^w :=
    sub_pos.mpr (rpow_lt_one hp.1 (hp.2.trans_lt ha') hw)
  have hf : ContinuousOn F (Icc 0 a) :=
    (continuousOn_const.mul (hc.log (fun p hp ↦ (hpos p hp).ne'))).sub
      (continuousOn_const.mul ((continuousOn_const.sub (continuous_rpow_const hw.le).continuousOn).log
        (fun p hp ↦ (he p hp).ne')))
  have hdf (p : ℝ) (hp : p ∈ interior (Icc 0 a)) :
      ∃ c : ℝ, HasDerivAt F c p ∧ 0 ≤ c := by
    rw [interior_Icc] at hp
    obtain ⟨d,hda,hbd⟩ := hd p hp
    have hh := he p (Ioo_subset_Icc_self hp)
    have hh' := hpos p (Ioo_subset_Icc_self hp)
    have hpp : 0 < p := hp.1
    have hb : HasDerivAt (fun x : ℝ ↦ 1 - x ^ w) (-(1*w*p^(w-1))) p :=
      ((hasDerivAt_id' p).rpow_const (Or.inl hpp.ne')).const_sub 1
    refine ⟨_, ((hda.log hh'.ne').const_mul w).sub ((hb.log hh.ne').const_mul N), ?_⟩
    change 0 ≤ w * (d / A p) - N * (-(1*w*p^(w-1)) / (1 - p^w))
    rw [rpow_sub_one hpp.ne']
    field_simp
    linarith only [hbd,mul_le_mul_of_nonneg_left hbd hw.le]
  have hmono : MonotoneOn F (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hf
    · intro p hp
      obtain ⟨_,h,_⟩ := hdf p hp
      exact h.differentiableAt.differentiableWithinAt
    · intro p hp
      obtain ⟨_,h,hc'⟩ := hdf p hp
      rwa [h.deriv]
  have h := hmono (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha.le
  simp only [F,h0,zero_rpow hw.ne',sub_zero,log_one,mul_zero] at h
  rw [one_div,log_inv]
  linarith

/-- The probability of a veto can be compared at different no-vote biases
when its reciprocal is a positive mixture of powers of the reciprocal bias.
The exponent at the endpoint can be nonintegral. -/
theorem mixture_comparison {ι : Type*} (S : Finset ι) (c b : ι → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hs : ∑ i ∈ S, c i = 1)
    {p a w : ℝ} (hp : 0 < p) (hpa : p ≤ a) (ha : a < 1)
    (he : (1 / a)^w ≤ ∑ i ∈ S, c i * (1 / a)^(b i)) :
    (1 / p)^w ≤ ∑ i ∈ S, c i * (1 / p)^(b i) := by
  have ha' := hp.trans_le hpa
  have hla : 0 < log (1/a) := log_pos ((one_lt_div ha').mpr ha)
  let t := log (1/p) / log (1/a)
  have ht : 1 ≤ t := (one_le_div hla).mpr
    (log_le_log (by positivity) (one_div_le_one_div_of_le hp hpa))
  have hi : (1 / a)^t = 1 / p := by
    rw [rpow_def_of_pos (by positivity)]
    unfold t
    rw [mul_div_cancel₀ _ hla.ne', exp_log (by positivity)]
  have heq (z : ℝ) : ((1 / a)^z)^t = (1 / p)^z := by
    rw [← rpow_mul (by positivity),mul_comm z,rpow_mul (by positivity),hi]
  have hh := (rpow_le_rpow (by positivity) he (by linarith : 0 ≤ t)).trans
    (rpow_arith_mean_le_arith_mean_rpow S c (fun i ↦ (1 / a)^(b i)) hc hs
      (fun i _ ↦ by positivity) ht)
  simpa only [heq] using hh

end P358.Rate
end
