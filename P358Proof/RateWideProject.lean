module

public import P358Proof.RateSparseLimit

@[expose] public section


/-!
# Projection at a variable power of the remaining electorate

Section 7 of SparseCoalitions.md uses a positive reserve A and a power d which
can grow with the dimension. The minimizing set gives control of every further
group. Its members have zero singleton gain, so the bound for the total gain
pays only for the remaining voters. No monotonicity of the rule is needed.
-/

noncomputable section
namespace P358.Wide
open Finset Real P358.Reduction P358.Rate

variable {n : ℕ} {P : V n → Prop} {A d l : ℝ}

private lemma tangent {x y u v : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hd : 1 ≤ d) (h : u / x^d * y^d ≤ v) :
    u - v ≤ d * u / x * (x-y) := by
  have ht := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith only [div_nonneg hy hx.le]) hd
  rw [show 1+(y/x-1) = y/x by ring, div_rpow hy hx.le] at ht
  have hb : u * (1 + d * (y/x-1)) ≤ v := by
    refine (mul_le_mul_of_nonneg_left ht hu).trans ?_
    rwa [← mul_div_assoc, ← div_mul_eq_mul_div]
  refine (sub_le_sub_left hb u).trans_eq ?_
  field_simp
  ring

private lemma improve (P : V n → Prop) (T : Finset (Fin n)) :
    prob P ≤ prob (Winner P T) := by
  simpa only [winner_empty] using pad (empty_subset T) P

private lemma rarity_nonneg (hp : 0 < prob P) : 0 ≤ log (1 / prob P) := by
  rw [one_div, log_inv]
  exact neg_nonneg.mpr (log_nonpos hp.le (prob_le _))

/-- Dividing by the remaining count instead of its fraction multiplies all
candidate scores by the same positive factor. -/
private lemma select (hn : 0 < n) (hp : 0 < prob P) (hA : 0 < A) (hd : 1 ≤ d)
    (hl : 0 < l) (hbudget : (A + log (1 / prob P)) * l ^ d ≤ A) :
    ∃ S : Finset (Fin n), l * n ≤ (n:ℝ) - S.card ∧
      Controlled (Winner P S)
        (d * (A + log (1 / prob (Winner P S))) / ((n:ℝ) - S.card)) := by
  let m (T : Finset (Fin n)) := (n:ℝ) - T.card
  let B (T : Finset (Fin n)) := A + log (1 / prob (Winner P T))
  let v (T : Finset (Fin n)) := B T / (m T)^d
  let I := univ.filter (fun T : Finset (Fin n) ↦ T.card < n)
  have he : ∅ ∈ I := mem_filter.mpr ⟨mem_univ _, by simpa using hn⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image I v ⟨_, he⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hp' (T) := hp.trans_le (improve P T)
  have hB (T) : A ≤ B T := le_add_of_nonneg_right (rarity_nonneg (hp' T))
  have hB' (T) := hA.trans_le (hB T)
  have hm (T : Finset (Fin n)) : 0 ≤ m T := by
    exact sub_nonneg.mpr (by exact_mod_cast (card_le_univ T).trans_eq (Fintype.card_fin n))
  have hm' : 0 < m S := sub_pos.mpr (by exact_mod_cast (mem_filter.mp hS).2)
  have hmin' (T : Finset (Fin n)) : v S * (m T)^d ≤ B T := by
    rcases (hm T).eq_or_lt with h | h
    · rw [← h, zero_rpow hd'.ne', mul_zero]
      exact (hB' T).le
    · have hT : T.card < n := by exact_mod_cast (sub_pos.mp h)
      exact (le_div_iff₀ (rpow_pos_of_pos h d)).mp
        (hmin T (mem_filter.mpr ⟨mem_univ _, hT⟩))
  refine ⟨S, ?_, ?_⟩
  · have hbase : B S / (m S)^d ≤ (A + log (1 / prob P)) / (n:ℝ)^d := by
      simpa only [v, B, m, winner_empty, card_empty, Nat.cast_zero, sub_zero] using hmin ∅ he
    have hu := add_pos_of_pos_of_nonneg hA (rarity_nonneg hp)
    apply (Real.rpow_le_rpow_iff (mul_pos hl hn').le hm'.le hd').mp
    apply (mul_le_mul_iff_right₀ hu).mp
    rw [Real.mul_rpow hl.le hn'.le, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hbudget.trans (hB S)) (by positivity)).trans ?_
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mp hbase
  · intro T
    rw [winner_join, ← log_le_log_iff (hp' _) (mul_pos (hp' _) (exp_pos _)),
      log_mul (hp' _).ne' (exp_pos _).ne', log_exp]
    have hdiff : m S - m (S ∪ T) ≤ (T.card : ℝ) := by
      have hh : ((S ∪ T).card : ℝ) ≤ S.card + (T.card:ℝ) := by exact_mod_cast card_union_le S T
      unfold m
      linarith only [hh]
    have ht := tangent hm' (hm (S ∪ T)) (hB' S).le hd (hmin' (S ∪ T))
    have hg := ht.trans (mul_le_mul_of_nonneg_left hdiff
      (div_nonneg (mul_nonneg hd'.le (hB' S).le) hm'.le))
    change log (prob (Winner P (S ∪ T))) ≤
      log (prob (Winner P S)) + d * B S / m S * T.card
    simp only [B, one_div, log_inv] at hg ⊢
    linarith only [hg]

/-- A fixed coalition with enough unspent voters, bounded small-group gains and
a total singleton gain controlled by the new rarity. -/
theorem project (hn : 0 < n) (hp : 0 < prob P) (hA : 0 < A) (hd : 1 ≤ d)
    (hl : 0 < l) (hbudget : (A + log (1 / prob P)) * l ^ d ≤ A)
    (hscale : d * (A + log (1 / prob P)) / (l * n) * √(n:ℝ) ≤ 1 / 5) :
    ∃ S : Finset (Fin n), l * n ≤ (n:ℝ) - S.card ∧ prob P ≤ prob (Winner P S) ∧
      (∀ T : Finset (Fin n), (T.card:ℝ) ≤ √(n:ℝ) →
        prob (Winner (Winner P S) T) / prob (Winner P S) ≤ exp 1) ∧
      gainSum (Winner P S) ≤ (3/2:ℝ) * d * (A + log (1 / prob (Winner P S))) := by
  obtain ⟨S, hS, hc⟩ := select hn hp hA hd hl hbudget
  have hp' := hp.trans_le (improve P S)
  have hm : 0 < (n:ℝ) - S.card := lt_of_lt_of_le (by positivity) hS
  have hd' := lt_of_lt_of_le zero_lt_one hd
  let B := A + log (1 / prob (Winner P S))
  let s := d * B / ((n:ℝ) - S.card)
  have hb : 0 < B := add_pos_of_pos_of_nonneg hA (rarity_nonneg hp')
  have hs : 0 < s := div_pos (mul_pos hd' hb) hm
  have hB : B ≤ A + log (1 / prob P) := add_le_add_right
    (log_le_log (by positivity) (one_div_le_one_div_of_le hp (improve P S))) _
  have hs' : s * √(n:ℝ) ≤ 1 / 5 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) hscale
    exact div_le_div₀ (mul_pos hd' (hb.trans_le hB)).le
      (mul_le_mul_of_nonneg_left hB hd'.le) (by positivity) hS
  refine ⟨S, hS, improve P S, ?_, ?_⟩
  · intro T hT
    have hu := (mul_le_mul_of_nonneg_left hT hs.le).trans hs'
    rw [div_le_iff₀ hp', mul_comm (exp 1)]
    exact (hc T).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (hu.trans (by norm_num))) hp'.le)
  · have hroot : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
    have hu := (le_mul_of_one_le_right hs.le hroot).trans hs'
    have he : exp s ≤ 3 / 2 := by
      linarith only [exp_slope s, mul_le_mul_of_nonneg_right hu (exp_pos s).le]
    have hv : s * ((n:ℝ) - S.card) = d * B := div_mul_cancel₀ _ hm.ne'
    refine (remaining_gains hp' hc).trans ?_
    change s * ((n:ℝ) - S.card) * exp s ≤ 3/2 * d * B
    rw [hv, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_right he (mul_pos hd' hb).le

end P358.Wide
end
