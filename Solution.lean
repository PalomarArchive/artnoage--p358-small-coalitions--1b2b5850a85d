module

public import Mathlib
public import P358Proof

@[expose] public section

/-!
# Proofs of the Challenge statements

The definitions are the ones of the proof development (`P358Proof`), which
`Challenge.lean` restates verbatim. Each theorem is a direct application of the
corresponding result of the development:

| Challenge | Development |
| --- | --- |
| `theorem_1` | `P358.sublinear_coalitions` |
| `theorem_1_fraction` | `P358.polynomial_coalitions` |
| `theorem_2` | `P358.Wide.superpolynomial` |
| `theorem_2_tenth` | `P358.Wide.tenth` |
| `proposition_1` | `P358.Wide.local_gain` |
| `not_lowDensityNoInfluentialCoalition` | `P358.one_tenth` |
| `density_ceiling` | `P358.Wide.density_ceiling` |
| `not_optimalDensityPolynomialPossibility` | `P358.no_polynomial_possibility` |
-/

namespace SmallCoalitions
open Filter OMA.S_bourgain_p358 P358

theorem theorem_1 {β : ℝ} (hβ : 0 < β)
    (f : ∀ n : ℕ, (Fin n → Bool) → Bool)
    (hd : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-β) ≤ expectation (f n)) :
    ∃ S : ∀ n : ℕ, Finset (Fin n),
      Tendsto (fun n ↦ ((S n).card : ℝ) / n) atTop (nhds 0) ∧
      Tendsto (fun n ↦ force (f n) (S n)) atTop (nhds 1) :=
  P358.sublinear_coalitions hβ f hd

theorem theorem_1_fraction {α β ε : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hβ : 0 < β) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = ⌊α * (n : ℝ)⌋₊ ∧ 1 - ε < force f S :=
  P358.polynomial_coalitions hα hα' hβ hε hε'

theorem theorem_2 {α δ ε : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hd : 0 < δ) (hd' : δ < min 1 (Real.log (1 / (1 - α)) / 100))
    (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      Real.exp (-((Real.log n) ^ (1 + δ))) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = ⌊α * (n : ℝ)⌋₊ ∧ 1 - ε < force f S :=
  P358.Wide.superpolynomial ha ha' hd hd' he he'

theorem theorem_2_tenth {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      Real.exp (-((Real.log n) ^ (1 + (1 / 2000 : ℝ)))) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = n / 10 ∧ 1 - ε < force f S :=
  P358.Wide.tenth he he'

/-- `J^+_T(f)` is the development's probability of the winner event of `accepts f`. -/
private lemma prob_winner_accepts {n : ℕ} (f : (Fin n → Bool) → Bool) (T : Finset (Fin n)) :
    P358.prob (P358.Winner (P358.accepts f) T) = force f T := by
  rw [P358.winner_iff, P358.force_eq, add_comm]

theorem proposition_1 (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool, 0 < expectation f →
      c * Real.log n ≤ Real.log (1 / expectation f) →
      Real.log (1 / expectation f) ≤ (Real.log n) ^ 2 →
      (∀ T : Finset (Fin n), (T.card : ℝ) ≤ √(n : ℝ) →
        force f T / expectation f ≤ Real.exp 1) →
      Real.log (1 / expectation f) * Real.log (Real.log n) / 60 ≤
        ∑ i : Fin n, (force f {i} - expectation f) / expectation f := by
  filter_upwards [P358.Wide.local_gain c hc] with n hn f hp hlo hhi hT
  have h := hn (P358.accepts f) (by rwa [P358.prob_accepts])
    (by rwa [P358.prob_accepts]) (by rwa [P358.prob_accepts])
    (fun T hT' ↦ by rw [prob_winner_accepts, P358.prob_accepts]; exact hT T hT')
  simpa only [P358.Rate.gainSum, prob_winner_accepts, P358.prob_accepts] using h

theorem not_lowDensityNoInfluentialCoalition : ¬ LowDensityNoInfluentialCoalition :=
  P358.one_tenth

theorem density_ceiling {α ρ δ : ℝ} (ha : 0 < α) (ha' : α < 1 / 2) (hr : 0 < ρ)
    (hr' : ρ < 1 / 2) (hd : 0 < δ)
    (hd' : δ < min 1 (Real.log (1 / (1 - (1 / 2 - ρ))) / 100)) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      expectation f ≤ 1 / 2 → NoInfluentialCoalition f α ρ →
      expectation f < Real.exp (-((Real.log n) ^ (1 + δ))) :=
  P358.Wide.density_ceiling ha ha' hr hr' hd hd'

theorem not_optimalDensityPolynomialPossibility :
    ¬ OptimalDensityPolynomialPossibility :=
  P358.no_polynomial_possibility

end SmallCoalitions
