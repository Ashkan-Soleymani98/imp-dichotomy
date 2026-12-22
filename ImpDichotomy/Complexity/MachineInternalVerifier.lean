import ImpDichotomy.Complexity.MachineIndexedConstraints
import ImpDichotomy.Complexity.MachineLabeledPolynomial
import ImpDichotomy.Complexity.MachineListLength
import ImpDichotomy.Complexity.MachineNatEquality
import ImpDichotomy.Complexity.Verifier

/-!
# A complete machine-certified verifier on the internal numbered encoding

The actual machines check certificate length, every indexed scoped constraint,
and nonzero polynomial evaluation. Their result agrees exactly with the
original verifier after its dependent bounded scopes/factors are erased to
natural indices. The external binary decoder and certificate-tag decoder
must still be compiled and connected to this internal representation.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace InternalVerifierMachine

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Data (Γ : Language D) := ℕ × (List (IndexedConstraintMachine.IndexedConstraint Γ) ×
  List IndexedPolynomialMachine.IndexedTerm)

def dataEncoding (Γ : Language D) : FinEncoding (Data Γ) :=
  ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding
    (FoldMachine.listEncoding (IndexedConstraintMachine.constraintEncoding Γ))
    (FoldMachine.listEncoding IndexedPolynomialMachine.termEncoding))

def encoding (Γ : Language D) : FinEncoding (Data Γ × List D) :=
  ProductMachine.encoding (dataEncoding Γ) (IndexedConstraintMachine.valuesEncoding (D := D))

noncomputable def verify (Γ : Language D) (label : D → RationalCoefficient) (pair : Data Γ × List D) : Bool :=
  decide (pair.2.length = pair.1.1) &&
    (IndexedConstraintMachine.checkAll Γ (pair.1.2.1, pair.2) &&
      decide ((LabeledPolynomialMachine.evaluate label (pair.1.2.2, pair.2)).numerator ≠ 0))

noncomputable def computableInPolyTime (Γ : Language D) (label : D → RationalCoefficient) :
    TM2ComputableInPolyTime (encoding Γ) finEncodingBoolBool (verify Γ label) := by
  let eC := FoldMachine.listEncoding (IndexedConstraintMachine.constraintEncoding Γ)
  let eT := FoldMachine.listEncoding IndexedPolynomialMachine.termEncoding
  let eV := IndexedConstraintMachine.valuesEncoding (D := D)
  let eBody := ProductMachine.encoding eC eT
  have hdata := productFirstTotalComputableInPolyTime (dataEncoding Γ) eV
  have hvalues := productSecondTotalComputableInPolyTime (dataEncoding Γ) eV
  have hdecl := MachineComposition.comp hdata (productFirstTotalComputableInPolyTime finEncodingNatBool eBody)
  have hbody := MachineComposition.comp hdata (productSecondTotalComputableInPolyTime finEncodingNatBool eBody)
  have hconstraints := MachineComposition.comp hbody (productFirstTotalComputableInPolyTime eC eT)
  have hterms := MachineComposition.comp hbody (productSecondTotalComputableInPolyTime eC eT)
  have hlength := MachineComposition.comp hvalues (ListLengthMachine.computableInPolyTime (singletonEncoding D))
  have hlengthPair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hlength hdecl
  have hlengthCheck := MachineComposition.comp hlengthPair natEqualityComputableInPolyTime
  have hconstraintArg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hconstraints hvalues
  have hconstraintCheck := MachineComposition.comp hconstraintArg (IndexedConstraintMachine.checkAllComputableInPolyTime Γ)
  have htermArg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hterms hvalues
  have htermCheck := MachineComposition.comp htermArg (LabeledPolynomialMachine.nonzeroComputableInPolyTime label)
  have hbodyPair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hconstraintCheck htermCheck
  have hbodyCheck := MachineComposition.comp hbodyPair BooleanListMachine.andComputableInPolyTime
  have hfinalPair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hlengthCheck hbodyCheck
  simpa only [Function.comp_def, verify] using
    MachineComposition.comp hfinalPair BooleanListMachine.andComputableInPolyTime

def prepare {Γ : Language D} {d : ℕ} (q : Input Γ d) : Data Γ :=
  (q.declarations.length, (q.constraints.map IndexedConstraintMachine.prepareConstraint,
    q.polynomial.terms.map IndexedPolynomialMachine.prepareTerm))

theorem certificateAssignment_lookup {Γ : Language D} {d : ℕ} (q : Input Γ d) (values : List D)
    (h : values.length = q.declarations.length) (i : Fin q.declarations.length) :
    values[i.val]? = some (certificateAssignment q values h i) := by
  have hi : i.val < values.length := by simpa only [h] using i.isLt
  simpa only [certificateAssignment, List.get_eq_getElem] using List.getElem?_eq_getElem hi

/-- Exact agreement for every certificate, including wrong lengths. All array
access is justified by the original dependent variable bounds in this theorem. -/
theorem verify_prepared (Γ : Language D) (label : D → RationalCoefficient) {d : ℕ}
    (q : Input Γ d) (values : List D) :
    verify Γ label (prepare q, values) = nonmembershipVerifier (fun a => (label a).value) q values := by
  apply Bool.eq_iff_iff.mpr
  by_cases hlen : values.length = q.declarations.length
  · let assignment := certificateAssignment q values hlen
    have hlookup : ∀ i, values[i.val]? = some (assignment i) := certificateAssignment_lookup q values hlen
    have hc := IndexedConstraintMachine.checkAll_prepared_of_lookup Γ values assignment hlookup q.constraints
    have hp := LabeledPolynomialMachine.nonzero_prepared_of_lookup label values assignment hlookup q.polynomial
    rw [nonmembershipVerifier, dif_pos hlen]
    simp only [verify, prepare, hlen, decide_true,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    rw [hc]
    simp only [decide_eq_true_eq] at hp
    rw [hp]
    simp only [List.all_eq_true, constraintCheck_eq_true, assignment, Function.comp_def]
  · simp [verify, prepare, nonmembershipVerifier, hlen]

end InternalVerifierMachine

end ImpDichotomy.Complexity
