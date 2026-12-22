# A Dichotomy Theorem for CSP-Based Ideal Membership

[![Lean](https://github.com/Ashkan-Soleymani98/imp-dichotomy/actions/workflows/lean.yml/badge.svg)](https://github.com/Ashkan-Soleymani98/imp-dichotomy/actions/workflows/lean.yml)
[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-315b7d)](lean-toolchain)
[![Mathlib 4.24.0](https://img.shields.io/badge/Mathlib-4.24.0-315b7d)](lakefile.lean)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache--2.0-42684d)](LICENSE)

Lean 4 formalization of the December 2026 manuscript by **Akbar Rafiey, Ashkan Soleymani, and Patrick Jaillet**.

[Main statements](MainResults.lean) · [Worked example](Example.lean) · [Paper-to-Lean index](RESULTS.md) · [Build instructions](#build-and-check) · [Axiom audit](Audit.lean) · [Cite the paper](#citation-and-provenance)

For a fixed finite constraint language $\Gamma$ on a finite rational domain $D$, and a fixed degree bound $d$, the input consists of a constraint instance and a rational polynomial of degree at most $d$. Does the polynomial vanish on every solution?

[Theorem 1.2](ImpDichotomy/Complexity/PaperMainTheorems.lean#L49 "theorem_1_2") classifies this problem by a finite rational span test. An endomorphism is [covered](ImpDichotomy/SpanCriterion.lean#L51 "Covered") if its image lies in a Taylor subdomain. Write $\nu_d(e)$ for the vector of all monomials of degree at most $d$ evaluated at the tuple of values of $e$. The criterion is

```math
\nu_d(\mathrm{id}_D) \in \mathrm{span}_{\mathbb{Q}}
\{\nu_d(e) \mid e \text{ is a covered endomorphism of } \Gamma\}.
```

If the test succeeds, ideal membership is in P. The proof also gives algorithms for bases of the evaluation and truncated ideal spaces and a spanning set of at most $\binom{n+d}{d}$ actual solutions. If the test fails, the problem is coNP-complete under polynomial-time many-one reductions at the same degree. Neither implication assumes P ≠ NP.

## One language, two degree bounds

The [supplementary worked example](Example.lean) applies Theorem 1.2 to the same ternary relation on the domain $`\{0,1,2\}`$ at two degrees. The relation contains the six triples $000,011,101,110,022,202$.

| Degree bound | Why the classification changes | Result |
| --- | --- | --- |
| 1 | Twice the evaluation vector of the map $(0,1,1)$ minus that of $(0,1,0)$ gives the identity's vector. Both maps are covered. | In P, with basis algorithms |
| 2 | The polynomial $X_2(X_2-1)$ vanishes on every covered map but takes the value $2$ on the identity. | coNP-complete |

The coordinates of each map list its values at $0,1,2$ in order. See the [degree-one identity](ImpDichotomy/Examples/RetractionDegree.lean#L92 "degree_one_reconstruction") and the [quadratic obstruction](ImpDichotomy/Examples/RetractionDegree.lean#L120 "quadratic_covered_zero") for the two proofs.

## Reading the proofs

Open [MainResults.lean](MainResults.lean) in the Lean editor. Use **Go to Definition** on a theorem name to inspect its hypotheses, conclusion, and proof. The [full index](RESULTS.md) follows the paper's numbering and lists [supplementary results](RESULTS.md#supplementary-results) separately.

| Start here | What the file establishes |
| --- | --- |
| [Span criterion](ImpDichotomy/SpanCriterion.lean#L70 "SpanCondition") · [finite test](ImpDichotomy/Preprocessing/SpanCheck.lean#L97 "spanConditionCheck") | The algebraic condition and its decidability |
| [Example 1.1](ImpDichotomy/Examples/BooleanAnd.lean#L16 "example_1_1") | Boolean AND preserves the example relation and satisfies the Taylor identities |
| [Theorem 1.2](ImpDichotomy/Complexity/PaperMainTheorems.lean#L49 "theorem_1_2") · [Theorem 1.3](ImpDichotomy/Complexity/PaperMainTheorems.lean#L79 "theorem_1_3") | The dichotomy and tractability under a Taylor polymorphism of the singleton expansion |
| [Corollary 1.4](ImpDichotomy/Complexity/PaperDegreeThreshold.lean#L20 "classification") · [Theorem 6.1](ImpDichotomy/PrescribedThreshold.lean#L103 "threshold_eq") | Classification by the first degree where the span condition fails, and examples realizing every positive threshold |
| [Theorem 1.5](ImpDichotomy/Complexity/UnconditionalPolynomialOutputs.lean#L55 "generated_instance_basis_and_certificate") · [Section 7](ImpDichotomy/Complexity/GroebnerNormalFormOutputs.lean#L128 "exists_generated_basis_and_normalForm") | Truncated reduced Gröbner bases in graded lexicographic order, degree-bounded certificates, and normal forms |
| [Theorem 3.5](ImpDichotomy/Reconstruction/CyclicIdentities.lean#L91 "fin_cyclic_mem_indicatorSpan_iff_pairs") · [Proposition 3.6](ImpDichotomy/Examples/ParitySharpness.lean#L169 "proposition_3_6") | Reconstruction from projections onto at most $2d$ variables and sharpness of the bound |
| [Barto–Kozik](ImpDichotomy/Algebra/TaylorCyclic.lean#L25 "exists_prime_cyclic_term") · [Bulatov–Zhuk](ImpDichotomy/Complexity/TaylorCSPTractability.lean#L51 "dichotomy") | The cyclic-term theorem and the finite CSP dichotomy, with the tractability proof following Zhuk's approach |

The [complexity definitions](ImpDichotomy/Complexity/Machine.lean#L71 "PolynomialTime") use Mathlib's TM2 Turing machines and measure time in the length of the binary encoding. The finite span test is executable. The complexity theorems prove the existence, correctness, and running time of the machines for each fixed language and degree.

## Build and check

Install [Lean via elan](https://lean-lang.org/install/), Git, and Python 3. The repository pins the [Lean toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json). From a terminal, run

```sh
git clone https://github.com/Ashkan-Soleymani98/imp-dichotomy.git
cd imp-dichotomy
lake exe cache get
./check.sh
```

The cache command downloads precompiled Mathlib dependencies. The first project build still compiles more than 2,200 local modules. Allow several hours and at least 15 GB of free disk space for the toolchain, dependencies, and build products.

`./check.sh` checks the module imports and paper links, builds the library, audits its axioms, and checks the main statements and worked example. The [audit](Audit.lean) traverses the transitive dependencies of every imported declaration in the `ImpDichotomy` namespace. It fails on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, including `sorryAx`.

After the build, you can inspect the classification and the example separately.

```sh
lake env lean MainResults.lean
lake env lean Example.lean
```

The [GitHub workflow](.github/workflows/lean.yml) reuses compiled project modules on pushes and pull requests. A manual **Run workflow** starts a fresh project build with only the Mathlib dependency cache. Every run checks the axioms and the example.

To inspect just the main theorem from another Lean file in this project, use

```lean
import ImpDichotomy.Complexity.PaperMainTheorems

#check ImpDichotomy.Complexity.PaperMainTheorems.theorem_1_2
#print axioms ImpDichotomy.Complexity.PaperMainTheorems.theorem_1_2
```

## Citation and provenance

**Paper** · Akbar Rafiey, Ashkan Soleymani, and Patrick Jaillet. *A Dichotomy Theorem for CSP-Based Ideal Membership*. December 2026 manuscript. [BibTeX](paper.bib)

**Lean formalization** · Ashkan Soleymani. *Lean formalization of A Dichotomy Theorem for CSP-Based Ideal Membership*. [Source repository](https://github.com/Ashkan-Soleymani98/imp-dichotomy). Include the commit you checked.

[CITATION.cff](CITATION.cff) records the software authorship and sets the manuscript as the preferred citation for GitHub's **Cite this repository** button.

The Lean formalization was developed with substantial assistance from OpenAI Codex. Lean checks the formal statements and their proofs. The [paper-to-Lean index](RESULTS.md) is provided so readers can compare those statements with the manuscript.

## License

The code and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE). The paper is a separate work.
