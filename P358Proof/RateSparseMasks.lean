module

public import P358Proof.RateSparseHidden

@[expose] public section


/-!
# Independent masks and the log likelihood ratio on winning completions

This identifies the fair thinning argument with the finite probability quantities in
SparseCoalitions.md (7) and (16). All logarithms are taken on the support of the winner law.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {w : Finset (ι → Bool)}

/-- Independent hiding with probability h for each coordinate of s. -/
def maskWeight (h : ℝ) (s t : Finset ι) : ℝ :=
  ∏ i ∈ s, if i ∈ t then h else 1 - h

private lemma level_insert (D : Finset ι → ℝ) (j : ℕ) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    level D j (insert i s) = (1 - (1/2 : ℝ)^j) * level D j s +
      (1/2 : ℝ)^j * level (fun t ↦ D (insert i t)) j s := by
  induction j generalizing s with
  | zero => simp [level]
  | succ j ih =>
    have h : ∀ t ∈ s.powerset, level D j (insert i t) =
        (1 - (1/2 : ℝ)^j) * level D j t +
        (1/2 : ℝ)^j * level (fun u ↦ D (insert i u)) j t :=
      fun _ ht ↦ ih (fun hx ↦ hi (mem_powerset.mp ht hx))
    rw [level, sum_powerset_insert hi, sum_congr rfl h, sum_add_distrib, ← mul_sum,
      ← mul_sum, level, level, card_powerset, card_powerset, card_insert_of_notMem hi,
      pow_succ, pow_succ]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma level_empty (D : Finset ι → ℝ) (j : ℕ) : level D j ∅ = D ∅ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [level]; simp [ih]

/-- Every surviving hidden set has exactly the product weight at h = 2^(-j). -/
theorem level_eq_masks (D : Finset ι → ℝ) (j : ℕ) (s : Finset ι) :
    level D j s = ∑ t ∈ s.powerset, maskWeight ((1/2)^j) s t * D t := by
  induction s using Finset.induction_on generalizing D with
  | empty => simp [level_empty, maskWeight]
  | @insert i s hi ih =>
    rw [level_insert _ _ hi, ih, ih, sum_powerset_insert hi, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun t ht ↦ ?_
      have hit : i ∉ t := fun h ↦ hi (mem_powerset.mp ht h)
      rw [maskWeight, maskWeight, prod_insert hi, if_neg hit, mul_assoc]
    · refine sum_congr rfl fun t _ ↦ ?_
      rw [maskWeight, maskWeight, prod_insert hi, if_pos (mem_insert_self _ _), mul_assoc]
      have h : ∀ k ∈ s, k ∈ insert i t ↔ k ∈ t := fun k hk ↦ by
        have hki : k ≠ i := fun e ↦ hi (e ▸ hk)
        simp [hki]
      exact congrArg (fun z ↦ (1/2 : ℝ)^j * (z * D (insert i t)))
        (prod_congr rfl fun k hk ↦ if_congr (h k hk).symm rfl rfl)

/-- At x the joint conditional mass is 1/count. Fixing vote i as well gives the
one-vote marginal count(erase i)/count. Average their log likelihood ratio. -/
def totalCorrelation (w : Finset (ι → Bool)) (s : Finset ι) : ℝ :=
  (∑ x ∈ w, log ((1 / count w s x) /
    ∏ i ∈ s, count w (s.erase i) x / count w s x)) / w.card

omit [DecidableEq ι] in
private def loss (w : Finset (ι → Bool)) (x : ι → Bool) (s : Finset ι) : ℝ :=
  s.card * log 2 - log (count w s x)

omit [DecidableEq ι] in
private lemma residual_eq_mean (hw : w.Nonempty) (s : Finset ι) :
    residual w s = (∑ x ∈ w, loss w x s) / w.card := by
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  simp only [loss, residual, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [sub_div, mul_div_cancel_left₀ _ hc.ne']

private lemma gap_loss {x : ι → Bool} (hx : x ∈ w) (s : Finset ι) :
    gap (loss w x) s = log ((1 / count w s x) /
      ∏ i ∈ s, count w (s.erase i) x / count w s x) := by
  have hc (t : Finset ι) : 0 < count w t x := count_pos t hx
  have hp (i : ι) (_ : i ∈ s) : count w (s.erase i) x / count w s x ≠ 0 :=
    (div_pos (hc _) (hc _)).ne'
  have he (i : ι) (hi : i ∈ s) :
      loss w x s - loss w x (s.erase i) =
        log 2 + log (count w (s.erase i) x / count w s x) := by
    have he' : ((s.erase i).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
    rw [loss, loss, log_div (hc _).ne' (hc _).ne', ← he']
    ring
  rw [gap, sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul,
    log_div (one_div_pos.mpr (hc _)).ne' (prod_ne_zero_iff.mpr hp), log_prod hp,
    one_div, log_inv, loss]
  ring

/-- Count form of the conditional information identity (7), at a fixed hidden set. -/
theorem gap_eq_totalCorrelation (hw : w.Nonempty) :
    gap (residual w) = totalCorrelation w := by
  funext s
  rw [gap, totalCorrelation, ← sum_congr rfl (fun x hx ↦ gap_loss hx s)]
  simp_rw [residual_eq_mean hw, gap]
  conv_rhs => rw [sum_sub_distrib, sum_comm (s := w), sub_div]
  congr 1
  conv_rhs => rw [sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_sub_distrib, sub_div]

variable [Fintype ι]

/-- Mean total correlation conditional on an independently masked winning ballot. -/
def delta (w : Finset (ι → Bool)) (h : ℝ) : ℝ :=
  ∑ t ∈ (univ : Finset ι).powerset, maskWeight h univ t * totalCorrelation w t

/-- Entropy telescope (16) with independent masks and the starting density term retained. -/
theorem mask_dyadic_gap (hw : w.Nonempty) (J : ℕ) :
    ∑ j ∈ range J, 2 ^ (j+1) * delta w ((1/2)^(j+1)) ≤
      2 * (log 2 * (∑ i, uniqueRate w i) - log ((2 : ℝ) ^ Fintype.card ι / w.card)) := by
  have h := ballot_dyadic_gap hw J
  simp_rw [gap_eq_totalCorrelation hw, level_eq_masks] at h
  exact h

end P358.SparseDyadic
end
