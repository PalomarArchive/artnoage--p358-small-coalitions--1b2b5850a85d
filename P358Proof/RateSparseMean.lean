module

public import P358Proof.RateSparseCells
public import P358Proof.RateSparseErasure

@[expose] public section


/-!
# The erasure moment with a fallback label

Each genuine label contributes a second moment under the uniform ballot law.
Relative to the winning ballot law this costs at most its fraction of the
winning ballots times `exp (-a)`. The fallback costs at most one more copy.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical

variable {n : ℕ} {P : V n → Prop}

private lemma small_group_power {S : Finset (Fin n)} {r : ℝ} (hp : 0 < prob P)
    (hs : prob (Winner P S) / prob P ≤ exp 1) (hr : 0 ≤ r) :
    prob (Winner P S) ^ r ≤ exp (-(r * (log (1 / prob P) - 1))) := by
  calc
    _ ≤ (exp 1 * prob P) ^ r :=
      rpow_le_rpow (prob_nn _) ((div_le_iff₀ hp).mp hs) hr
    _ = _ := by
      rw [rpow_def_of_pos (mul_pos (exp_pos _) hp), log_mul (exp_pos _).ne' hp.ne',
        log_exp, one_div, log_inv]
      congr 1
      ring

/-- Under the joint law, one label costs its relative size times `exp (-a)`. -/
theorem slice_mean_bound (j : ℕ) {g : Finset (V n)} {T : Finset (Fin n)}
    (hp : 0 < prob P) (hg : g ⊆ wins P) (hs : prob (Winner P T) / prob P ≤ exp 1) :
    let h := (1 / 2 : ℝ)^(j+1)
    let a := h / (2 - h) * (log (1 / prob P) - 1)
    (∑ z, joint (wins P) (j+1) z * (if z.2 ∈ g then sliceG g T z else 0)) ≤
      exp (-a) * ((g.card : ℝ) / (wins P).card) := by
  intro h a
  have hw := wins_nonempty hp
  have hw' : 0 < ((wins P).card : ℝ) := by exact_mod_cast card_pos.mpr hw
  have hh : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr : 0 ≤ h / (2 - h) :=
    div_nonneg (by unfold h; positivity) (by linarith only [hh])
  have hd := slice_mass hw hg (j+1) T (sliceG g T) (by
    intro s x y hxy
    exact congrArg (fun u ↦ u / (2 : ℝ) ^ (s \ T).card) (count_eq_visible g hxy))
  rw [← prob_wins P] at hd
  apply le_of_mul_le_mul_left _ hp
  refine hd.trans_le ?_
  calc
    _ = ∑ z : Atom n, coinWeight (j+1) z * (projMean g T z)^2 := by
      refine sum_congr rfl fun z _ ↦ ?_
      rw [sq, ← mul_assoc]
      rfl
    _ ≤ prob (Winner P T) ^ (h / (2 - h)) * ((g.card : ℝ) / (2 : ℝ)^n) :=
      fixed_group_erasure_sq P j hg T
    _ ≤ exp (-a) * ((g.card : ℝ) / (2 : ℝ)^n) :=
      mul_le_mul_of_nonneg_right (small_group_power hp hs hr) (by positivity)
    _ = _ := by
      rw [prob_wins]
      field_simp

/-- Moment bound (12) with an additional fallback value of `exp (-a)`.
The selected label can depend on the entire ballot and mask. -/
theorem mean_bound {R : Type*} [Fintype R] (j : ℕ)
    {g : R → Finset (V n)} {T : R → Finset (Fin n)}
    {G : Atom n → ℝ} {M : ℝ}
    (hp : 0 < prob P)
    (hb : ∀ S : Finset (Fin n), (S.card : ℝ) ≤ √(n : ℝ) →
      prob (Winner P S) / prob P ≤ exp 1)
    (hg : ∀ r, g r ⊆ wins P) (hT : ∀ r, ((T r).card : ℝ) ≤ √(n : ℝ))
    (_hM : 0 < M) (hm : (∑ r, ((g r).card : ℝ)) ≤ M * (wins P).card) :
    let h := (1 / 2 : ℝ)^(j+1)
    let a := h / (2 - h) * (log (1 / prob P) - 1)
    (∀ z, z.2 ∈ wins P → (G z = exp (-a) ∨ ∃ r, z.2 ∈ g r ∧ G z = sliceG (g r) (T r) z)) →
    ∑ z, joint (wins P) (j+1) z * G z ≤ (M + 1) * exp (-a) := by
  intro h a hG
  let w := wins P
  let J := joint w (j+1)
  let d (r : R) (z : Atom n) := if z.2 ∈ g r then sliceG (g r) (T r) z else 0
  have hw : w.Nonempty := wins_nonempty hp
  have hcard : 0 < (w.card : ℝ) := by exact_mod_cast card_pos.mpr hw
  have hsum : ∑ z, J z = 1 := joint_sum hw (j+1)
  have hmass : ∑ r, ((g r).card : ℝ) / w.card ≤ M := by
    rw [← sum_div]
    exact (div_le_iff₀ hcard).mpr hm
  have hd (z : Atom n) (r : R) : 0 ≤ d r z := by
    unfold d
    split
    · exact sliceG_nonneg _ _ _
    · exact le_rfl
  calc
    _ ≤ ∑ z, J z * (exp (-a) + ∑ r, d r z) := by
      refine sum_le_sum fun z _ ↦ ?_
      by_cases hz : z.2 ∈ wins P
      · apply mul_le_mul_of_nonneg_left _ (joint_nonneg _ _ _)
        rcases hG z hz with he | ⟨r, hr, he⟩
        · exact he.trans_le (le_add_of_nonneg_right (sum_nonneg fun r _ ↦ hd z r))
        · have hs : d r z ≤ ∑ i, d i z :=
            single_le_sum (fun i _ ↦ hd z i) (mem_univ r)
          rw [show d r z = sliceG (g r) (T r) z by simp [d, hr]] at hs
          exact (he.trans_le hs).trans (le_add_of_nonneg_left (exp_pos _).le)
      · simp only [J, w, joint, if_neg hz, zero_mul, le_refl]
    _ = exp (-a) + ∑ r, ∑ z, J z * d r z := by
      simp only [mul_add, mul_sum, sum_add_distrib, ← sum_mul, hsum, one_mul]
      rw [sum_comm]
    _ ≤ exp (-a) + ∑ r, exp (-a) * (((g r).card : ℝ) / w.card) := by
      exact add_le_add_right (sum_le_sum fun r _ ↦
        slice_mean_bound j hp (hg r) (hb _ (hT r))) _
    _ ≤ exp (-a) + exp (-a) * M := by
      rw [← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hmass (exp_pos _).le) _
    _ = _ := by ring

end P358.SparseDyadic
end
