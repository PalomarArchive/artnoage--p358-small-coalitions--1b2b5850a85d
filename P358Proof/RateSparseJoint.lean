module

public import P358Proof.RateSparseGain
public import P358Proof.RateSparseScales

@[expose] public section


/-!
# Entropy inputs for the adaptive label comparison

Use the hidden mask and the entire ballot as atoms. The reference weight keeps the
visible ballot and replaces the conditional law on the hidden votes by the product of
its marginals. The comparison only uses nonnegativity and positivity on the support.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset Real P358.SparseEntropy
open scoped Classical

variable {n : ℕ} {P : V n → Prop} {w : Finset (V n)}

/-- A hidden set paired with a complete ballot. -/
abbrev Atom (n : ℕ) := Finset (Fin n) × V n

/-- Uniform winner paired with an independent mask at scale j. -/
def joint (w : Finset (V n)) (j : ℕ) (z : Atom n) : ℝ :=
  if z.2 ∈ w then maskWeight ((1/2)^j) univ z.1 / w.card else 0

/-- Weight of the same observation times the product of its one-vote marginals. -/
def reference (w : Finset (V n)) (j : ℕ) (z : Atom n) : ℝ :=
  maskWeight ((1/2)^j) univ z.1 / w.card * count w z.1 z.2 *
    ∏ i ∈ z.1, count w (z.1.erase i) z.2 / count w z.1 z.2

private lemma all_masks : (univ : Finset (Fin n)).powerset = univ := by
  ext s
  simp

private lemma mass_nonneg (w : Finset (V n)) (j : ℕ) (s : Finset (Fin n)) :
    0 ≤ maskWeight ((1/2)^j) univ s / w.card := by
  refine div_nonneg (prod_nonneg fun i _ ↦ ?_) (by positivity)
  split
  · positivity
  · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

lemma joint_nonneg (w : Finset (V n)) (j : ℕ) (z : Atom n) : 0 ≤ joint w j z := by
  unfold joint
  split
  · exact mass_nonneg w j z.1
  · exact le_rfl

lemma reference_nonneg (w : Finset (V n)) (j : ℕ) (z : Atom n) : 0 ≤ reference w j z := by
  unfold reference
  refine mul_nonneg (mul_nonneg (mass_nonneg w j z.1) ?_) (prod_nonneg fun _ _ ↦ ?_)
  all_goals unfold count; positivity

lemma reference_pos {j : ℕ} {z : Atom n} (hz : 0 < joint w j z) : 0 < reference w j z := by
  unfold joint at hz
  split at hz
  · rename_i hx
    exact mul_pos (mul_pos hz (count_pos _ hx))
      (prod_pos fun _ _ ↦ div_pos (count_pos _ hx) (count_pos _ hx))
  · exact (lt_irrefl _ hz).elim

private lemma level_one (j : ℕ) (s : Finset (Fin n)) : level (fun _ ↦ 1) j s = 1 := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    have h : (0 : ℝ) < s.powerset.card := by
      exact_mod_cast card_pos.mpr (powerset_nonempty s)
    rw [level]
    simp only [ih, sum_const, nsmul_eq_mul, mul_one, div_self h.ne']

theorem joint_sum (hw : w.Nonempty) (j : ℕ) : ∑ z, joint w j z = 1 := by
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  have h := level_one j (univ : Finset (Fin n))
  rw [level_eq_masks, all_masks] at h
  simp only [mul_one] at h
  rw [Fintype.sum_prod_type, ← h]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [joint, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hc.ne'

/-- The actual divergence in the label comparison is the same delta as in (16). -/
theorem joint_kl (w : Finset (V n)) (j : ℕ) :
    kl (joint w j) (reference w j) = delta w ((1/2)^j) := by
  rw [kl, Fintype.sum_prod_type, delta, all_masks]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [totalCorrelation, ← mul_div_assoc, mul_div_right_comm, mul_sum]
  have hs : ∑ x, joint w j (s,x) * log (joint w j (s,x) / reference w j (s,x)) =
      ∑ x ∈ w, joint w j (s,x) * log (joint w j (s,x) / reference w j (s,x)) := by
    refine (sum_subset (subset_univ w) ?_).symm
    intro x _ hx
    simp [joint, hx]
  rw [hs]
  refine sum_congr rfl fun x hx ↦ ?_
  simp only [joint, if_pos hx, reference]
  by_cases h : maskWeight ((1/2)^j) univ s / w.card = 0
  · simp only [h, zero_mul]
  congr 2
  rw [mul_assoc, div_mul_eq_div_div, div_self h, div_mul_eq_div_div]

/-- Concrete form of the entropy bound with the same kl as SparseEntropy.adaptive_label. -/
theorem joint_telescope (hp : 0 < prob P) (J : ℕ) :
    ∑ j ∈ range J, 2 ^ (j+1) *
        kl (joint (wins P) (j+1)) (reference (wins P) (j+1)) ≤
      2 * (log 2 * (∑ i, (prob (Winner P {i}) - prob P) / prob P) - log (1 / prob P)) := by
  simp_rw [joint_kl]
  exact entropy_telescope hp J

/-- Endpoint slope Q at scale j. -/
def slope (P : V n → Prop) (j : ℕ) : ℝ :=
  2 ^ j * level (residual (wins P)) j univ

theorem slope_zero (hp : 0 < prob P) : slope P 0 = log (1 / prob P) := by
  rw [slope, level, pow_zero, one_mul, residual_univ (wins_nonempty hp),
    Fintype.card_fin, prob_wins, one_div, inv_div]

theorem slope_bound (hp : 0 < prob P) (j : ℕ) :
    slope P j ≤ log 2 * ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  have hw := wins_nonempty hp
  have h := terminal (residual_diminishing hw) (residual_empty _) j univ
  simp_rw [residual_singleton hw, uniqueRate_eq_gain hp] at h
  rw [← mul_sum] at h
  exact h

private lemma slope_mul (P : V n → Prop) (j : ℕ) :
    (1/2 : ℝ)^j * slope P j = level (residual (wins P)) j univ := by
  rw [slope, ← mul_assoc, ← mul_pow]
  norm_num

/-- Instantiate the entropy and support assumptions in the adaptive comparison.
The label, its two moment bounds and the bias estimates remain hypotheses. -/
theorem of_ballot_label {R : Type*} [Fintype R] (hp : 0 < prob P) (j : ℕ)
    {G cost : Atom n → ℝ} {M a : ℝ} (test : R → Atom n → ℝ) (label : Atom n → R)
    {F₀ F Fsq err loss : ℝ}
    (hs : ∀ z, 0 < joint (wins P) (j+1) z → 0 < G z)
    (hg : ∀ z, 0 ≤ G z) (ht : ∀ r z, 0 ≤ test r z)
    (he : ∀ z, 0 < joint (wins P) (j+1) z →
      test (label z) z = exp ((-log (G z) - cost z) / 2))
    (hm : 0 < M) (htot : ∑ r, ∑ z, reference (wins P) (j+1) z * test r z ≤ M)
    (hmean : ∑ z, joint (wins P) (j+1) z * G z ≤ M * exp (-a))
    (hF : F₀ ≤ Fsq) (ha : (1/2)^(j+1) * ((log (1 / prob P) - 1) / 2) ≤ a)
    (hcost : ∑ z, joint (wins P) (j+1) z * cost z ≤ (1/2)^(j+1) * (8 * (F - Fsq)) + loss)
    (herr : 3 * log M + loss ≤ (1/2)^(j+1) * err) :
    SparseScales.Step (log (1 / prob P)) (slope P j) (slope P (j+1)) F₀ F err := by
  let D := log (1 / prob P)
  let h := (1/2 : ℝ)^(j+1)
  let A (k : ℕ) := level (residual (wins P)) k univ
  let Δ := kl (joint (wins P) (j+1)) (reference (wins P) (j+1))
  have hw := wins_nonempty hp
  have hh : 0 < h := by unfold h; positivity
  have hstep : A j + Δ ≤ 2 * A (j+1) := by
    have h' := step (residual_diminishing hw) j univ
    rw [gap_eq_totalCorrelation hw, level_eq_masks (totalCorrelation (wins P))] at h'
    unfold Δ
    rw [joint_kl]
    exact h'
  refine SparseScales.of_label test label (joint_nonneg _ _) (joint_sum hw _)
    (reference_nonneg _ _) (fun z hz ↦ ⟨reference_pos hz, hs z hz⟩) hg ht he hm htot hmean
    (H₀ := D - A j) (H := D - A (j+1)) (deriv := (A (j+1) - Δ) / h)
    hh ?_ ?_ ?_ ?_ hF ha hcost herr
  · have hhalf : 2 * h = (1/2 : ℝ)^j := by unfold h; rw [pow_succ]; ring
    rw [hhalf, slope_mul, sub_sub_cancel]
  · unfold h
    rw [slope_mul, sub_sub_cancel]
  · rw [mul_div_cancel₀ _ hh.ne']
    linarith only [hstep]
  · rw [mul_div_cancel₀ _ hh.ne', sub_sub_cancel, sub_sub_cancel]

end P358.SparseDyadic
end
