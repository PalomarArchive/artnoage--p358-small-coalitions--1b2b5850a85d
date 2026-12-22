module

public import P358Proof.RateSparseConclusion
public import P358Proof.RateSparseGeneral

@[expose] public section


/-!
# Small coalitions for rare Boolean outcomes

All theorems here have no unproved hypotheses about coalitions. The definition of
`force` is the probability of at least one successful completion on the chosen set.
Averaging over the full cube simply repeats each outside ballot the same number of times.
-/
noncomputable section
namespace P358
open Finset Filter OMA.S_bourgain_p358 SparseLimit
open scoped Classical
variable {n : ℕ}


theorem force_eq (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    force f S = Iplus f S + expectation f := by
  rw [Iplus, sub_add_cancel]
  rfl

/-- The main theorem. The group is chosen before the outside votes. -/
theorem polynomial_coalitions {α β ε : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hβ : 0 < β) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = ⌊α * (n : ℝ)⌋₊ ∧ 1 - ε < force f S := by
  simp_rw [force_eq]
  exact SparseGeneral.arbitrary_fraction (@potential) ballot_step hα hα' hβ hε hε'

/-- The negative answer under the low-density convention, for exactly n/10 voters. -/
theorem one_tenth : ¬ LowDensityNoInfluentialCoalition :=
  no_low_density_family

/-- A fixed influence cap below one half precludes polynomial density. -/
theorem density_upper {α δ β : ℝ}
    (hα : 0 < α) (hα' : α < 1/2) (hδ : 0 < δ) (hδ' : δ < 1/2) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) ≤ expectation f → expectation f ≤ 1 / 2 →
        ¬ NoInfluentialCoalition f α δ :=
  SparseGeneral.no_small_coalition_of_poly_density (@potential) ballot_step hα hα' hδ hδ' hβ

/-- The proposed universal polynomial lower bound in Question 2.1 fails. -/
theorem no_polynomial_possibility : ¬ OptimalDensityPolynomialPossibility :=
  SparseGeneral.no_optimal_density_polynomial_possibility (@potential) ballot_step

private lemma force_le_one (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    force f S ≤ 1 := by
  unfold force cubeProb
  apply (div_le_one (by positivity : 0 < (2:ℝ)^n)).mpr
  have hc : (univ : Finset (Fin n → Bool)).card = 2^n := by simp
  exact_mod_cast (card_le_card (subset_univ _)).trans_eq hc

/-- A single sequence of coalitions with vanishing relative size and failure probability. -/
theorem sublinear_coalitions {β : ℝ} (hβ : 0 < β)
    (f : ∀ n : ℕ, (Fin n → Bool) → Bool)
    (hd : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-β) ≤ expectation (f n)) :
    ∃ S : ∀ n : ℕ, Finset (Fin n),
      Tendsto (fun n ↦ ((S n).card : ℝ) / n) atTop (nhds 0) ∧
      Tendsto (fun n ↦ force (f n) (S n)) atTop (nhds 1) := by
  let L (n : ℕ) (s : Finset (Fin n)) := max ((s.card:ℝ) / n) (1 - force (f n) s)
  have ex (n : ℕ) : ∃ s, ∀ t, L n s ≤ L n t := by
    obtain ⟨s,_,hs⟩ := exists_min_image univ (L n) univ_nonempty
    exact ⟨s,fun t ↦ hs t (mem_univ t)⟩
  choose S hS using ex
  have bound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, L n (S n) < ε := by
    let a := min (ε/2) (1/2)
    have ha : 0 < a := lt_min (by positivity) (by norm_num)
    have ha' : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have he : a < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [hd, polynomial_coalitions ha ha' hβ ha ha', eventually_gt_atTop 0]
      with n h hn hn'
    obtain ⟨s,hc,hw⟩ := hn (f n) h
    refine (hS n s).trans_lt (max_lt ?_ ?_)
    · refine lt_of_le_of_lt ?_ he
      rw [hc, div_le_iff₀ (by positivity : (0:ℝ) < n)]
      exact Nat.floor_le (by positivity)
    · linarith only [he,hw]
  refine ⟨S, Metric.tendsto_nhds.mpr ?_, Metric.tendsto_nhds.mpr ?_⟩
  · intro ε he
    filter_upwards [bound ε he] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (le_max_left _ _).trans_lt hn
  · intro ε he
    filter_upwards [bound ε he] with n hn
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (force_le_one _ _))]
    exact (le_max_right _ _).trans_lt hn

end P358
end
