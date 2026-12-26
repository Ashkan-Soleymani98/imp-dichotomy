# A Dichotomy Theorem for CSP-Based Ideal Membership

[![arXiv:2612.40016](https://img.shields.io/badge/arXiv-2612.40016-b31b1b)](https://arxiv.org/abs/2612.40016)
[![Lean](https://github.com/Ashkan-Soleymani98/imp-dichotomy/actions/workflows/lean.yml/badge.svg)](https://github.com/Ashkan-Soleymani98/imp-dichotomy/actions/workflows/lean.yml)
[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-315b7d)](lean-toolchain)
[![Mathlib 4.24.0](https://img.shields.io/badge/Mathlib-4.24.0-315b7d)](lakefile.lean)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache--2.0-42684d)](LICENSE)

This is a Lean 4 formalization of the [paper](https://arxiv.org/abs/2612.40016) by Akbar Rafiey, Ashkan Soleymani, and Patrick Jaillet.

[Main statements](MainResults.lean) · [Worked example](Example.lean) · [Paper-to-Lean index](RESULTS.md) · [Build instructions](#build-and-check) · [Axiom audit](Audit.lean) · [Cite the paper](#citation-and-provenance)

Does a given polynomial vanish on every solution of a constraint satisfaction problem (CSP)? The complexity of this ideal membership problem can change with the degree bound, even when the allowed constraints stay the same.

Fix a finite constraint language $\Gamma$ over a finite set $D$ of rational numbers and a degree bound $d$. The input is a CSP instance over this language and a rational polynomial of degree at most $d$.

[Theorem 1.2](ImpDichotomy/Complexity/PaperMainTheorems.lean#L49 "theorem_1_2") classifies the problem using a finite test. Call an endomorphism [covered](ImpDichotomy/SpanCriterion.lean#L51 "Covered") if its image lies in a Taylor subdomain. Form the vector $\nu_d(e)$ by evaluating all monomials of degree at most $d$ on the tuple of values of $e$. Can we write the identity's vector as a rational linear combination of the vectors for covered endomorphisms?

```math
\nu_d(\mathrm{id}_D) \in \mathrm{span}_{\mathbb{Q}}
\{\nu_d(e) \mid e \text{ is a covered endomorphism of } \Gamma\}.
```

If so, ideal membership is in P. The algorithms also compute bases for the evaluation space and the degree truncation of the ideal. For an instance with $n$ variables, they find at most $\binom{n+d}{d}$ solutions whose evaluation vectors span the evaluation space.

If the condition fails, ideal membership is coNP-complete under polynomial-time many-one reductions that preserve the degree bound. Both conclusions hold without assuming P ≠ NP.

## A hardness threshold at degree two

In the [supplementary worked example](Example.lean), raising the degree bound from one to two changes the outcome of the span test. The language has just one ternary relation on $`\{0,1,2\}`$. Its six allowed triples are $000,011,101,110,022,202$.

The triples in the table describe maps. Each lists the map's values at $0,1,2$ in that order.

| Degree bound | Why the test succeeds or fails | Result |
| --- | --- | --- |
| 1 | Double the evaluation vector of $(0,1,1)$ and subtract that of $(0,1,0)$. Both maps are covered, and the [result is the identity's vector](ImpDichotomy/Examples/RetractionDegree.lean#L92 "degree_one_reconstruction"). | In P, with basis algorithms |
| 2 | The [quadratic](ImpDichotomy/Examples/RetractionDegree.lean#L120 "quadratic_covered_zero") $X_2(X_2-1)$ vanishes on every covered map and takes the value $2$ on the identity. | coNP-complete |

## Reading the proofs

Open [MainResults.lean](MainResults.lean) in your Lean editor and use **Go to Definition** on a theorem name to see its statement and proof. If you're reading along with the paper, the [index](RESULTS.md) follows its numbering and lists the [supplementary results](RESULTS.md#supplementary-results) separately.

| Lean proofs | What they show |
| --- | --- |
| [Span criterion](ImpDichotomy/SpanCriterion.lean#L70 "SpanCondition") · [finite test](ImpDichotomy/Preprocessing/SpanCheck.lean#L97 "spanConditionCheck") | The span condition is decidable. |
| [Example 1.1](ImpDichotomy/Examples/BooleanAnd.lean#L16 "example_1_1") | Boolean AND preserves the relation in the example and satisfies the Taylor identities. |
| [Theorem 1.2](ImpDichotomy/Complexity/PaperMainTheorems.lean#L49 "theorem_1_2") · [Theorem 1.3](ImpDichotomy/Complexity/PaperMainTheorems.lean#L79 "theorem_1_3") | The dichotomy holds at each fixed degree. If the singleton expansion has a Taylor polymorphism, ideal membership is in P at every fixed degree. |
| [Corollary 1.4](ImpDichotomy/Complexity/PaperDegreeThreshold.lean#L20 "classification") · [Theorem 6.1](ImpDichotomy/PrescribedThreshold.lean#L103 "threshold_eq") | Once the test fails, it fails at every higher degree. Any positive integer can be the first failing degree. |
| [Theorem 1.5](ImpDichotomy/Complexity/UnconditionalPolynomialOutputs.lean#L55 "generated_instance_basis_and_certificate") · [Section 7](ImpDichotomy/Complexity/GroebnerNormalFormOutputs.lean#L128 "exists_generated_basis_and_normalForm") | When the test succeeds, the algorithms compute the truncated reduced Gröbner basis in graded lexicographic order, normal forms, and degree-bounded membership certificates. |
| [Theorem 3.5](ImpDichotomy/Reconstruction/CyclicIdentities.lean#L91 "fin_cyclic_mem_indicatorSpan_iff_pairs") · [Proposition 3.6](ImpDichotomy/Examples/ParitySharpness.lean#L169 "proposition_3_6") | Projections onto at most $2d$ variables suffice for local reconstruction. The bound is sharp. |
| [Barto and Kozik](ImpDichotomy/Algebra/TaylorCyclic.lean#L25 "exists_prime_cyclic_term") · [Bulatov and Zhuk](ImpDichotomy/Complexity/TaylorCSPTractability.lean#L51 "dichotomy") | The cyclic-term theorem and the finite CSP dichotomy. The proof of tractability follows Zhuk's approach. |

You can run the finite span test in Lean. The [complexity definitions](ImpDichotomy/Complexity/Machine.lean#L71 "PolynomialTime") use Mathlib's TM2 Turing machines. For each fixed language and degree bound, the proofs establish the existence and correctness of the required machines and bound their running time in terms of the binary input length.

## Build and check

Install [Lean via elan](https://lean-lang.org/install/), Git, and Python 3. The repository pins the [Lean toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json).

Allow several hours and at least 15 GB of free disk space for the first build. The cache command downloads precompiled Mathlib dependencies, but Lean still has to compile more than 2,200 modules in this project.

```sh
git clone https://github.com/Ashkan-Soleymani98/imp-dichotomy.git
cd imp-dichotomy
lake exe cache get
./check.sh
```

`./check.sh` checks the module imports and links to the proofs before building the library. It then audits the axioms and verifies the main statements and worked example.

The [audit](Audit.lean) traces the dependencies of every imported declaration in the `ImpDichotomy` namespace. It allows only `propext`, `Classical.choice`, and `Quot.sound`. It fails if any proof relies, even indirectly, on another axiom such as `sorryAx`.

Once the library builds, you can check the main results and the example separately.

```sh
lake env lean MainResults.lean
lake env lean Example.lean
```

To see the statement of Theorem 1.2 and the axioms it uses, put the following in another Lean file in this project.

```lean
import ImpDichotomy.Complexity.PaperMainTheorems

#check ImpDichotomy.Complexity.PaperMainTheorems.theorem_1_2
#print axioms ImpDichotomy.Complexity.PaperMainTheorems.theorem_1_2
```

On pushes and pull requests, the [GitHub workflow](.github/workflows/lean.yml) reuses compiled project modules. Choose **Run workflow** to rebuild the project from scratch using only the Mathlib dependency cache. Every run checks the axioms and the worked example.

## Citation and provenance

> Akbar Rafiey, Ashkan Soleymani, and Patrick Jaillet. *A Dichotomy Theorem for CSP-Based Ideal Membership*. [arXiv:2612.40016](https://arxiv.org/abs/2612.40016) [cs.CC], 2026.

[PDF](https://arxiv.org/pdf/2612.40016) · [DOI](https://doi.org/10.48550/arXiv.2612.40016) · [BibTeX](paper.bib) · [LaTeX `\bibitem`](paper-bibitem.tex) · [CITATION.cff](CITATION.cff)

If you use the Lean proofs, please also cite [this repository](https://github.com/Ashkan-Soleymani98/imp-dichotomy) and include the commit hash so readers can check the same version.

The [paper-to-Lean index](RESULTS.md) links each numbered result to its page in [arXiv v1](https://arxiv.org/pdf/2612.40016v1) and its Lean proof. The formalization was developed with substantial assistance from OpenAI Codex.

## License

The [Apache License, Version 2.0](LICENSE) covers the code and documentation in this repository. The paper is a separate work.
