module

public import Mathlib

@[expose] public section

/-!
# Statement definitions

The definitions of the P358 problem statements and of `J^+_S` (`P358.force`).
This block is copied verbatim from `Challenge.lean` (same text, same order), so that
Comparator sees identical constants, including the auxiliary proof terms Lean
generates for the numeral `2`. Keep the two copies identical.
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
