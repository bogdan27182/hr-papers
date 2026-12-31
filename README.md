# The Halpern iteration: two Lean formalizations

Let `T` be a nonexpansive map, `u` an anchor and `(λ_n)` a sequence of
parameters. The Halpern iteration is `x_{n+1} = λ_n u + (1 - λ_n) T x_n`. This
repository contains Lean proofs of two results on the choice of `(λ_n)`, both
answering questions of S. Reich. They accompany two unpublished manuscripts by
Bogdan Dumitru, which are not included here.

| | Reich's problem in Banach spaces | Parameters in Hilbert spaces |
|---|---|---|
| Manuscript | *A negative answer to a problem of Reich on the Halpern iteration* | *The parameter sequences for which the Halpern iteration converges in Hilbert spaces* |
| Statements | [ReichChallenge.lean](ReichChallenge.lean) | [HilbertChallenge.lean](HilbertChallenge.lean) |
| Proofs | [ReichSolution.lean](ReichSolution.lean), [ReichHalpern/](ReichHalpern) | [HilbertSolution.lean](HilbertSolution.lean), [HalpernHilbert/](HalpernHilbert) |
| Metadata | [palomar/reich/](palomar/reich) | [palomar/hilbert/](palomar/hilbert) |

The layout follows the [Palomar](https://palomar-registry.org/) registry. Each
statement file imports only Mathlib and is meant to be read by a mathematician.
The matching solution file proves the same statements, and `lake comparator`
checks that the two agree and that the proofs use only the axioms `propext`,
`Quot.sound` and `Classical.choice`. The two results are separate submissions.

## Reich's problem in Banach spaces

Reich asked in 1983 whether every Banach space admits a sequence `(λ_n)` such
that the iteration converges to a fixed point of `T` for every nonexpansive
self-map `T` of a weakly compact convex set with the fixed point property.

- **Negative answer.** If the norm is not Gateaux differentiable at some nonzero
  point, no sequence in `[0, 1]` works. The counterexamples are maps of compact
  convex sets of dimension at most two. This covers the plane with the maximum
  norm, `c₀`, `ℓ₁`, `ℓ_∞`, `L₁[0, 1]`, and `C(K)` if `K` has at least two points.
- **Compact convex sets.** In every real normed space, some sequence in `[0, 1]`
  works for all nonexpansive self-maps of compact convex sets if and only if the
  norm is Gateaux differentiable at every nonzero point. In this case
  `λ_n = 1/(n+2)` works.
- **One explicit map** of the square with the maximum norm for which the
  iteration diverges for all `λ_n = (n+2)^(-a)`, `0 < a ≤ 1`.

Known before: convergence in uniformly smooth spaces under conditions on
`(λ_n)` (Reich 1980, Xu 2002); convergence of the implicit path on compact convex
sets for smooth norms, and an explicit planar map for which it diverges
(Zavidovique 2019); and divergence of one map in a space with the maximum norm
for sufficiently regular parameters, including `(n+2)^(-a)` with `0 < a ≤ 1`,
which can be deduced from work of Vigeral on stochastic games (2010, 2013).
What remains open here is the case of weakly compact sets in infinite-dimensional
smooth spaces that the known positive results do not cover.

## Parameters in Hilbert spaces

Reich also asked for the necessary and sufficient conditions on `(λ_n)`. Put
`S_n(θ) = (1 - λ_n) S_{n-1}(θ) + λ_n exp(-i n θ)` with `S_{-1} = 0`.

- **Characterization.** In a Hilbert space of dimension at least two, a sequence
  in `[0, 1]` that is not identically zero makes the iteration converge for
  every nonexpansive map with a fixed point if and only if `S_n(θ) → 0` for every
  `θ` in `(0, 2π)`. The limit is the fixed point nearest to `u`.
- **Rotations decide.** It suffices to test the rotations of one plane.
- **Real line.** For a sequence in `(0, 1)` the condition is `Σ λ_n = ∞` and
  `S_n(π) → 0`.
- **Comparison.** The condition lies strictly between a sufficient condition of
  Wittmann (1992) and a necessary condition of Suzuki (2009), who showed that
  `λ_n → 0` and `Σ λ_n = ∞` are not sufficient and called the question open.

The question for other Banach spaces is not addressed.

## Novelty

We know of no earlier proof of the two main results. The search covered arXiv,
OpenAlex, Semantic Scholar, zbMATH and the web. MathSciNet and Google Scholar
were not searched, and some of the older papers, including Reich's, were
consulted only through later papers that quote them. The metadata files say which.

## Checking the proofs

Install Lean's toolchain manager `elan`, then run in this folder:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb palomar/reich/formalization.yaml
ruby scripts/validate-formalization.rb palomar/hilbert/formalization.yaml
./scripts/verify-comparator.sh palomar/reich/comparator.json
./scripts/verify-comparator.sh palomar/hilbert/comparator.json
```

The comparator script needs Linux, Python 3 and `bwrap`. It should end with
`Your solution is okay!`. Lean and Mathlib are pinned to v4.37.1.

## Submitting to Palomar

Use the [submission form](https://submit.palomar-registry.org/) once for each
result, with the same repository and full 40-character commit SHA:

| Submission | Comparator configuration | Metadata |
|---|---|---|
| Reich's problem | `palomar/reich/comparator.json` | `palomar/reich/formalization.yaml` |
| Hilbert spaces | `palomar/hilbert/comparator.json` | `palomar/hilbert/formalization.yaml` |

## Authorship, AI use and licence

Bogdan Dumitru is the author and is responsible for the work. The mathematical
results and proofs, the Lean code, the first drafts of the manuscripts and this
package were produced with the AI assistant Claude (Anthropic, model Claude Opus
5.6, in Claude Code) at the author's direction. The state of review is recorded
in the metadata files.

The repository is released under the Apache License 2.0; see [LICENSE](LICENSE).
