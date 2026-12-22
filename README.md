# A Dichotomy Theorem for CSP-Based Ideal Membership

[![Lean](https://github.com/Ashkan-Soleymani98/imp-dichotomy/actions/workflows/lean.yml/badge.svg)](https://github.com/Ashkan-Soleymani98/imp-dichotomy/actions/workflows/lean.yml)
[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-315b7d)](lean-toolchain)
[![Mathlib 4.24.0](https://img.shields.io/badge/Mathlib-4.24.0-315b7d)](lakefile.lean)

Lean 4 formalization of the paper by **Ashkan Soleymani, Patrick Jaillet, and Akbar Rafiey**.

[Main statements](MainResults.lean) · [Paper-to-Lean index](RESULTS.md) · [Build instructions](#build-and-check) · [Axiom audit](Audit.lean)

For a fixed finite constraint language $\Gamma$ on a finite rational domain $D$, and a fixed degree bound $d$, the input consists of a constraint instance and a rational polynomial of degree at most $d$. Does the polynomial vanish on every solution?

[Theorem 1.1](ImpDichotomy/Complexity/PaperMainTheorems.lean#L49) classifies this problem by a finite rational span test. An endomorphism is [covered](ImpDichotomy/SpanCriterion.lean#L51) if its image lies in a Taylor subdomain. Write $\nu_d(e)$ for all monomials of degree at most $d$ evaluated at the tuple of values of $e$. The criterion is

$$
\nu_d(\mathrm{id}_D) \in \operatorname{span}_{\mathbb Q}
\{\nu_d(e) \mid e \text{ is a covered endomorphism of } \Gamma\}.
$$

If the test succeeds, ideal membership is in P. The proof also gives algorithms for bases of the evaluation and truncated ideal spaces and a spanning set of at most $\binom{n+d}{d}$ actual solutions. If the test fails, the problem is coNP-complete under polynomial-time many-one reductions at the same degree. Neither implication assumes P ≠ NP.

## Reading the proofs

Open [MainResults.lean](MainResults.lean) in the Lean editor. Use **Go to Definition** on a theorem name to inspect its hypotheses, conclusion, and proof. The [full index](RESULTS.md) follows the numbering of the manuscript used for this formalization, including the appendices.

| Start here | What the file establishes |
| --- | --- |
| [Span criterion](ImpDichotomy/SpanCriterion.lean#L70) · [finite test](ImpDichotomy/Preprocessing/SpanCheck.lean#L97) | The algebraic condition and its decidability |
| [Theorems 1.1 and 1.3](ImpDichotomy/Complexity/PaperMainTheorems.lean#L49) | The dichotomy and tractability under a Taylor polymorphism of the singleton expansion |
| [Theorem 1.2](ImpDichotomy/Complexity/UnconditionalPolynomialOutputs.lean#L55) · [normal forms](ImpDichotomy/Complexity/GroebnerNormalFormOutputs.lean#L128) | Truncated reduced Gröbner bases in graded lexicographic order, degree-bounded certificates, and normal forms |
| [Theorem 3.5](ImpDichotomy/Reconstruction/CyclicIdentities.lean#L91) · [Proposition 3.6](ImpDichotomy/Examples/ParitySharpness.lean#L169) | Reconstruction from projections onto at most $2d$ variables and sharpness of the bound |
| [Barto–Kozik](ImpDichotomy/Algebra/TaylorCyclic.lean#L25) · [Bulatov–Zhuk](ImpDichotomy/Complexity/TaylorCSPTractability.lean#L51) | The cyclic-term theorem and the finite CSP dichotomy, with the tractability proof following Zhuk's approach |

The [complexity definitions](ImpDichotomy/Complexity/Machine.lean#L71) use Mathlib's TM2 Turing machines and measure time in the length of the binary encoding. The complexity results prove existence and correctness of polynomial-time machines. This repository is a proof library. The finite span test is executable, and the complexity theorems can be inspected as Lean statements.

## Build and check

Install [Lean via elan](https://lean-lang.org/install/) and Git. The repository pins the [Lean toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json). From a terminal, run

```sh
git clone https://github.com/Ashkan-Soleymani98/imp-dichotomy.git
cd imp-dichotomy
lake exe cache get
./check.sh
```

The cache command downloads precompiled Mathlib dependencies. The first project build still compiles more than 2,200 local modules. Allow several hours and at least 15 GB of free disk space for the toolchain, dependencies, and build products.

`./check.sh` runs `lake build` and `lake env lean Audit.lean`. The [audit](Audit.lean) traverses the transitive dependencies of every imported declaration in the `ImpDichotomy` namespace. It fails on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, including `sorryAx`. The [workflow](.github/workflows/lean.yml) also checks import coverage and the main statements. To run those checks separately, use

```sh
python3 scripts/check_imports.py
lake env lean MainResults.lean
```

To inspect just the main theorem from another Lean file in this project, use

```lean
import ImpDichotomy.Complexity.PaperMainTheorems

#check ImpDichotomy.Complexity.PaperMainTheorems.theorem_1_1
#print axioms ImpDichotomy.Complexity.PaperMainTheorems.theorem_1_1
```

## Citation and provenance

For the mathematical results, cite Ashkan Soleymani, Patrick Jaillet, and Akbar Rafiey, *A Dichotomy Theorem for CSP-Based Ideal Membership*. For the Lean development, use [CITATION.cff](CITATION.cff) and include the commit you checked.

The Lean formalization was developed with substantial assistance from OpenAI Codex. Lean checks the formal statements and their proofs. The [paper-to-Lean index](RESULTS.md) is provided so readers can compare those statements with the manuscript.
