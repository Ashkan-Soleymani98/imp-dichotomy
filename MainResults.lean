import ImpDichotomy

/-!
# A Dichotomy Theorem for CSP-Based Ideal Membership

Open this file in the Lean editor and use “Go to Definition” on any name
below. Run `lake env lean MainResults.lean` to display the statements and
the axioms used by the main results. See RESULTS.md for the paper index.
-/

open ImpDichotomy ImpDichotomy.Complexity

-- The fixed-degree classification and the executable finite criterion.
#check PaperMainTheorems.theorem_1_1
#check PaperMainTheorems.PositiveOutputPrograms
#check PaperMainTheorems.classification_from_check

-- Theorems 1.2 and 1.3, followed by Corollary 1.4.
#check UnconditionalPolynomialOutputs.generated_instance_basis_and_certificate
#check PaperMainTheorems.theorem_1_3
#check PaperDegreeThreshold.classification

-- Algebraic and complexity foundations.
#check ImpDichotomy.Algebra.hasTaylor_exists_prime_cyclic_polymorphism
#check FiniteCSPDichotomy.dichotomy
#check Reconstruction.fin_cyclic_mem_indicatorSpan_iff_pairs
#check RestrictedSingletonHardness.restricted_singletons_npComplete
#check GroebnerNormalFormOutputs.exists_generated_basis_and_normalForm

-- Audit.lean checks every declaration in the project namespace.
#print axioms PaperMainTheorems.theorem_1_1
#print axioms UnconditionalPolynomialOutputs.generated_instance_basis_and_certificate
#print axioms PaperMainTheorems.theorem_1_3
#print axioms ImpDichotomy.Algebra.hasTaylor_exists_prime_cyclic_polymorphism
#print axioms FiniteCSPDichotomy.dichotomy
