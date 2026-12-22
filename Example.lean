import ImpDichotomy.Complexity.PaperMainTheorems
import ImpDichotomy.Examples.RetractionDegree

/-!
# One constraint language, two complexity classes

Run `lake env lean Example.lean` after `lake build`. This supplementary
example (C.4) has domain {0, 1, 2} and one ternary relation, consisting
of the triples 000, 011, 101, 110, 022, and 202. We keep this relation
and the rational labels fixed and change only the degree bound.
-/

namespace ImpDichotomy.Tutorial

open Complexity Complexity.PaperMainTheorems Examples.RetractionDegree

-- At degree one, twice the evaluation vector of (0, 1, 1) minus that
-- of (0, 1, 0) gives the identity's vector. Both maps are covered.
-- At degree two, X₂(X₂ − 1) vanishes on every covered map but takes
-- the value 2 on the identity. See the proofs in RetractionDegree.lean.
#check degree_one_reconstruction
#check quadratic_covered_zero
#check quadratic_identity

/-- The finite test succeeds exactly at degrees zero and one. -/
theorem check_iff (d : ℕ) :
    Preprocessing.spanConditionCheck language d label = true ↔ d < 2 :=
  (span_check_correct language d label).trans (spanCondition_iff d)

/-- The positive branch supplies both the decision algorithm and the bases. -/
theorem degree_one :
    InP (BinaryInput.generatedMembershipLanguage language 1 label) ∧
      PositiveOutputPrograms language 1 label :=
  ⟨inP_of_span language 1 label label_injective spanCondition_one,
    outputs_of_span language 1 label label_injective spanCondition_one⟩

/-- The same test now selects the coNP-complete branch of Theorem 1.2. -/
theorem degree_two :
    CoNPComplete (BinaryInput.generatedMembershipLanguage language 2 label) :=
  coNPComplete_of_not_span language 2 (Equiv.refl (Fin 3)) label label_injective
    not_spanCondition_two

#print axioms degree_one
#print axioms degree_two

end ImpDichotomy.Tutorial
