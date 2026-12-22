module

public import Mathlib

@[expose] public section

/-!
# Small coalitions and projections of subsets of the Boolean cube

This file is the statement a reader audits. It contains only definitions and
theorem statements; every proof is `sorry` here and is supplied by `Solution.lean`.

## Setting

The Boolean cube `{0,1}^n` is `Fin n → Bool`, with the uniform (normalized counting)
probability. A Boolean function is `f : (Fin n → Bool) → Bool`; it is the indicator of
the set `A = {x : f x = true}`. For a set `S ⊆ [n]` of coordinates (a *coalition*):

* `expectation f = μ(A)` is the probability that `f = 1`;
* `P358.force f S = J⁺_S(f)` is the probability that the votes outside `S` can be
  completed to a point of `A`, i.e. the measure of the projection of `A` onto the
  coordinates outside `S` (each outside assignment is counted `2^|S|` times, so the
  normalized count over full ballots is exactly the measure of the projection). The
  coalition `S` is fixed in advance; the completion may depend on the outside votes;
* `Iplus f S = I⁺_S(f) = J⁺_S(f) - μ(A)` is the influence of `S` towards one.

The definitions in namespace `OMA.S_bourgain_p358` are copied verbatim from the problem
statement files for entry P358 (two questions of J. Bourgain, J. Kahn and G. Kalai,
*Influential coalitions for Boolean functions I: Constructions*, Theory of Computing 20
(2024), No. 4, arXiv:1409.3033: the question on page 3 and Question 2.1).

## Results

The theorems correspond to the paper *Small coalitions and projections of subsets of the
Boolean cube* (see `formalization.yaml`). All logarithms are natural.

* `theorem_1` and `theorem_1_fraction`: Theorem 1 (density at least `n^{-β}`).
* `theorem_2` and `theorem_2_tenth`: Theorem 2 (density at least `exp (-(log n)^(1+δ))`).
* `proposition_1`: Proposition 1 (lower bound for the total influence `B`).
* `not_lowDensityNoInfluentialCoalition`: negative answer to the page-3 question.
* `density_ceiling`: the consequence for Question 2.1 stated after Theorem 2.
* `not_optimalDensityPolynomialPossibility`: the polynomial range proposed in
  Question 2.1 is impossible.
-/

namespace OMA.S_bourgain_p358

/-- Uniform probability of a predicate on the Boolean cube `{0,1}^n`:
the number of points satisfying `P`, divided by `2^n`. -/
noncomputable def cubeProb {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n

/-- `E f = μ{f = 1}` for a Boolean function on `{0,1}^n`. -/
noncomputable def expectation {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  cubeProb (fun x ↦ f x = true)

/-- `I^+_S(f)`: influence of the coalition `S` toward one: the probability that the
votes outside `S` extend to a `1` by varying the coordinates in `S`, minus `E f`. -/
noncomputable def Iplus {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) : ℝ :=
  cubeProb (fun x : Fin n → Bool ↦
    ∃ y : Fin n → Bool, f y = true ∧ ∀ i : Fin n, i ∉ S → x i = y i) -
    expectation f

/-- Every coalition of size at most `(1/2-δ)n` has `I^+_S(f) < α`. -/
def NoInfluentialCoalition {n : ℕ} (f : (Fin n → Bool) → Bool)
    (α δ : ℝ) : Prop :=
  ∀ S : Finset (Fin n), (S.card : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) →
    Iplus f S < α

/-- The page-3 question of Bourgain, Kahn and Kalai, as an existence statement: a fixed
`β > 0` and a family of Boolean functions with density in `(n^{-β}, 1/2]` such that no
coalition of size `0.1 n` (here `n / 10` in `ℕ`) has influence `Ω(1)`, i.e. for every
`c > 0`, eventually `I^+_S(f_n) < c` for all such `S`. The bound `E f ≤ 1/2` excludes
the trivial constant function `1`. -/
def LowDensityNoInfluentialCoalition : Prop :=
  ∃ β : ℝ, 0 < β ∧
    ∃ f : ∀ n : ℕ, (Fin n → Bool) → Bool, ∃ N₀ : ℕ,
      (∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ (-β) < expectation (f n) ∧ expectation (f n) ≤ 1 / 2) ∧
      ∀ c : ℝ, 0 < c → ∃ Nc : ℕ, ∀ n : ℕ, Nc ≤ n →
        ∀ S : Finset (Fin n), S.card = n / 10 → Iplus (f n) S < c

/-- The polynomial-density possibility left open after Question 2.1: for all `α > 0`
and `0 < δ < 1/2` there are `β > 0` and, for all large `n`, Boolean functions with
`n^{-β} < E f < 1/2` and `I^+_S(f) < α` for every coalition of size at most
`(1/2-δ)n`. -/
def OptimalDensityPolynomialPossibility : Prop :=
  ∀ α δ : ℝ, 0 < α → 0 < δ → δ < 1 / 2 →
    ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ f : (Fin n → Bool) → Bool,
        (n : ℝ) ^ (-β) < expectation f ∧ expectation f < 1 / 2 ∧
          NoInfluentialCoalition f α δ

end OMA.S_bourgain_p358

namespace P358
open OMA.S_bourgain_p358

/-- `J^+_S(f)`: the probability that the outside votes can be completed to a win, that
is, the measure of the projection of `{f = 1}` onto the coordinates outside `S`.
It equals `Iplus f S + expectation f`. -/
noncomputable def force {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ :=
  cubeProb (fun x : Fin n → Bool ↦
    ∃ y : Fin n → Bool, f y = true ∧ ∀ i : Fin n, i ∉ S → x i = y i)

end P358

namespace SmallCoalitions
open Filter OMA.S_bourgain_p358 P358

/-- **Theorem 1.** Let `β > 0` and let `f n` be Boolean functions on `{0,1}^n` with
`E (f n) ≥ n^{-β}` for all large `n`. Then one sequence of coalitions `S n ⊆ [n]`
satisfies `|S n| / n → 0` and `J^+_{S n}(f n) → 1`. No monotonicity is assumed. -/
theorem theorem_1 {β : ℝ} (hβ : 0 < β)
    (f : ∀ n : ℕ, (Fin n → Bool) → Bool)
    (hd : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-β) ≤ expectation (f n)) :
    ∃ S : ∀ n : ℕ, Finset (Fin n),
      Tendsto (fun n ↦ ((S n).card : ℝ) / n) atTop (nhds 0) ∧
      Tendsto (fun n ↦ force (f n) (S n)) atTop (nhds 1) := by
  sorry

/-- **Theorem 1, fixed fraction and error.** Let `0 < α < 1`, `β > 0` and `0 < ε < 1`.
For all large `n`, every Boolean function with `E f ≥ n^{-β}` admits a coalition of
exactly `⌊α n⌋` coordinates with `J^+_S(f) > 1 - ε`. -/
theorem theorem_1_fraction {α β ε : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hβ : 0 < β) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = ⌊α * (n : ℝ)⌋₊ ∧ 1 - ε < force f S := by
  sorry

/-- **Theorem 2.** Let `0 < α, ε < 1` and `0 < δ < min 1 (log (1/(1-α)) / 100)`. For all
large `n`, every Boolean function with `E f ≥ exp (-(log n)^(1+δ))` admits a coalition of
exactly `⌊α n⌋` coordinates with `J^+_S(f) > 1 - ε`. -/
theorem theorem_2 {α δ ε : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hd : 0 < δ) (hd' : δ < min 1 (Real.log (1 / (1 - α)) / 100))
    (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      Real.exp (-((Real.log n) ^ (1 + δ))) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = ⌊α * (n : ℝ)⌋₊ ∧ 1 - ε < force f S := by
  sorry

/-- **Theorem 2 at a tenth of the voters** (`α = 1/10`, `δ = 1/2000`). For `0 < ε < 1`
and all large `n`, every Boolean function with `E f ≥ exp (-(log n)^(1+1/2000))` admits
a coalition of exactly `n / 10` coordinates with `J^+_S(f) > 1 - ε`. -/
theorem theorem_2_tenth {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      Real.exp (-((Real.log n) ^ (1 + (1 / 2000 : ℝ)))) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = n / 10 ∧ 1 - ε < force f S := by
  sorry

/-- **Proposition 1.** Write `p = E f`, `N = log n`, `D = log (1/p)` and
`B = ∑ i, (J^+_{i}(f) - p) / p`. Fix `c > 0`. For all large `n`: if `p > 0`,
`c N ≤ D ≤ N^2`, and `J^+_T(f) ≤ e p` for every coalition `T` with `|T| ≤ √n`, then
`B ≥ D log N / 60`. -/
theorem proposition_1 (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool, 0 < expectation f →
      c * Real.log n ≤ Real.log (1 / expectation f) →
      Real.log (1 / expectation f) ≤ (Real.log n) ^ 2 →
      (∀ T : Finset (Fin n), (T.card : ℝ) ≤ √(n : ℝ) →
        force f T / expectation f ≤ Real.exp 1) →
      Real.log (1 / expectation f) * Real.log (Real.log n) / 60 ≤
        ∑ i : Fin n, (force f {i} - expectation f) / expectation f := by
  sorry

/-- **Negative answer to the page-3 question.** No fixed `β > 0` and family of Boolean
functions with density in `(n^{-β}, 1/2]` makes every coalition of `n / 10` voters have
influence tending to `0`. -/
theorem not_lowDensityNoInfluentialCoalition : ¬ LowDensityNoInfluentialCoalition := by
  sorry

/-- **Density ceiling for Question 2.1.** Let `0 < α < 1/2`, `0 < ρ < 1/2` and
`0 < δ < min 1 (log (1/(1-(1/2-ρ))) / 100)`. For all large `n`, a Boolean function with
`E f ≤ 1/2` in which every coalition of size at most `(1/2 - ρ) n` has `I^+_S(f) < α`
satisfies `E f < exp (-(log n)^(1+δ))`. (The paper's cap `λ` and coalition fraction
`α` correspond to `α` and `1/2 - ρ` here.) -/
theorem density_ceiling {α ρ δ : ℝ} (ha : 0 < α) (ha' : α < 1 / 2) (hr : 0 < ρ)
    (hr' : ρ < 1 / 2) (hd : 0 < δ)
    (hd' : δ < min 1 (Real.log (1 / (1 - (1 / 2 - ρ))) / 100)) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      expectation f ≤ 1 / 2 → NoInfluentialCoalition f α ρ →
      expectation f < Real.exp (-((Real.log n) ^ (1 + δ))) := by
  sorry

/-- **The polynomial possibility in Question 2.1 fails.** -/
theorem not_optimalDensityPolynomialPossibility :
    ¬ OptimalDensityPolynomialPossibility := by
  sorry

end SmallCoalitions
