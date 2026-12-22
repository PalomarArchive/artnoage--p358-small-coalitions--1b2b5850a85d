# Small coalitions and projections of subsets of the Boolean cube

A Lean 4 formalization of the manuscript *Small coalitions and projections of subsets
of the Boolean cube* by Vaios Laschos ([doi:10.5281/zenodo.25533716](https://doi.org/10.5281/zenodo.25533716)), prepared for the
[Palomar registry](https://palomar-registry.org/).

## What is proved

Take any Boolean rule on $n$ independent fair votes, and let $p$ be the probability that
it returns one. A coalition $S$ is chosen before the vote; after seeing all votes outside
$S$ it may complete the ballot in any way. The probability that a winning completion
exists is $J_S^+$, the measure of the projection of $\{f=1\}$ onto the coordinates
outside $S$. Its excess over $p$ is the influence $I_S^+$ of $S$ towards one.

* **Theorem 1.** If $p \ge n^{-C}$ for a fixed $C$, there are coalitions with
  $|S|/n \to 0$ and $J_S^+ \to 1$. No monotonicity is assumed.
* **Theorem 2.** Fix $0<\alpha,\varepsilon<1$ and
  $0<\delta<\min(1,\tfrac1{100}\log\tfrac1{1-\alpha})$. For all large $n$, if
  $p \ge \exp(-(\log n)^{1+\delta})$, some $S$ of size exactly $\lfloor\alpha n\rfloor$
  satisfies $J_S^+ > 1-\varepsilon$. At $\alpha = 1/10$ one may take $\delta = 1/2000$.
* **Proposition 1.** The entropy estimate $B \ge \tfrac1{60} D \log N$ on the total
  influence, under (1.6) and (1.7) of the manuscript.

These answer two questions of Bourgain, Kahn and Kalai
([Theory of Computing 20 (2024), No. 4](https://theoryofcomputing.org/articles/v020a004/)),
collected as P358 in Paata Ivanisvili's
[collection of problems of J. Bourgain](https://github.com/paatai/bourgain-problems):
the question on page 3 has a negative answer, and the polynomial density range
suggested after Question 2.1 is impossible.

## Repository map

| File | Content |
| --- | --- |
| `Challenge.lean` | The statements a reader audits: definitions and eight theorems, each with `sorry`. |
| `Solution.lean` | The same eight theorems, each proved from the development. |
| `comparator.json` | The declarations `lake comparator` checks. |
| `formalization.yaml` | Provenance, authorship, AI disclosure, fidelity notes. |
| `P358Proof/` | The proof development (54 modules, about 15,000 lines). |
| `P358Proof/Statements.lean` | A verbatim copy of the Challenge definitions, used by the development. |

| Manuscript | Challenge declaration | Development |
| --- | --- | --- |
| Theorem 1 | `SmallCoalitions.theorem_1` | `P358.sublinear_coalitions` |
| Theorem 1, fixed fraction | `SmallCoalitions.theorem_1_fraction` | `P358.polynomial_coalitions` |
| Theorem 2 | `SmallCoalitions.theorem_2` | `P358.Wide.superpolynomial` |
| Theorem 2 at a tenth | `SmallCoalitions.theorem_2_tenth` | `P358.Wide.tenth` |
| Proposition 1 | `SmallCoalitions.proposition_1` | `P358.Wide.local_gain` |
| Page-3 question | `SmallCoalitions.not_lowDensityNoInfluentialCoalition` | `P358.one_tenth` |
| Question 2.1, density ceiling | `SmallCoalitions.density_ceiling` | `P358.Wide.density_ceiling` |
| Question 2.1, polynomial range | `SmallCoalitions.not_optimalDensityPolynomialPossibility` | `P358.no_polynomial_possibility` |

In `density_ceiling` the manuscript's parameters $(\lambda, \alpha)$ appear as
$(\alpha, 1/2-\rho)$. The Lean proof of Theorem 2 replaces the martingale derivation of
(4.7) in the manuscript by monotone compression and a formalized total-influence
estimate; the conclusion is the same.

## Checking

Requires Linux, Elan, Git, Python 3 and `bwrap`.

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

Every compared theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and AI disclosure

The argument, the Lean formalization and the manuscript were produced by AI systems
(Claude by Anthropic, Codex by OpenAI, Gemini by Google) under the direction of Vaios
Laschos. No independent human review of the mathematics has taken place yet.

The development was first written for Lean v4.33.1 and Mathlib v4.33.1. This repository
ports it to Lean v4.37.1, Mathlib v4.37.1 and the Lean module system. The port changes
only module headers and imports, renames `Finset.prod_le_prod` to
`Finset.prod_le_prod₀` (three call sites), and moves the statement definitions into
`P358Proof/Statements.lean`.

The scripts in `scripts/` come from the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) (Apache-2.0).
