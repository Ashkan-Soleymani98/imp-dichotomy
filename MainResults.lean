import ImpDichotomy

/-!
# A Dichotomy Theorem for CSP-Based Ideal Membership

Akbar Rafiey, Ashkan Soleymani, and Patrick Jaillet (2026).
Page references follow [arXiv:2612.40016v1](https://arxiv.org/pdf/2612.40016v1).

Open this file in the Lean editor and use “Go to Definition” on any name
below. Run `lake env lean MainResults.lean` to display the statements and
the axioms used by the main results. See RESULTS.md for the paper index.
-/

open ImpDichotomy ImpDichotomy.Complexity

-- Example 1.1 (p. 3). Boolean AND preserves the relation and is Taylor.
#check Examples.BooleanAnd.example_1_1

-- Theorem 1.2 (p. 5). The fixed-degree classification and the finite test.
#check PaperMainTheorems.theorem_1_2
#check PaperMainTheorems.PositiveOutputPrograms
#check PaperMainTheorems.classification_from_check

-- Theorem 1.3 (p. 5) and Corollary 1.4 (p. 6). Taylor tractability and thresholds.
#check PaperMainTheorems.theorem_1_3
#check PaperDegreeThreshold.classification
#check PaperDegreeThreshold.infinite_iff_singleton_taylor
#check PaperDegreeThreshold.finite_bound_of_no_singleton_taylor
#check PrescribedThreshold.threshold_eq

-- Theorem 1.5 (p. 7) and Section 7. Truncated bases, certificates and normal forms.
#check UnconditionalPolynomialOutputs.generated_instance_basis_and_certificate
#check GroebnerNormalFormOutputs.exists_generated_basis_and_normalForm
#check TruncatedGroebnerClassification.generated_instance_output_dichotomy

-- Algebraic and complexity foundations.
#check ImpDichotomy.Algebra.hasTaylor_exists_prime_cyclic_polymorphism
#check FiniteCSPDichotomy.dichotomy
#check Reconstruction.fin_cyclic_mem_indicatorSpan_iff_pairs
#check RestrictedSingletonHardness.restricted_singletons_npComplete

-- Audit.lean checks every declaration in the project namespace.
#print axioms PaperMainTheorems.theorem_1_2
#print axioms PaperMainTheorems.theorem_1_3
#print axioms PaperDegreeThreshold.classification
#print axioms UnconditionalPolynomialOutputs.generated_instance_basis_and_certificate
#print axioms ImpDichotomy.Algebra.hasTaylor_exists_prime_cyclic_polymorphism
#print axioms FiniteCSPDichotomy.dichotomy
