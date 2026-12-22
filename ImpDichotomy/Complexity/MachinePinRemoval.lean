import ImpDichotomy.Complexity.MachineIndexShift
import ImpDichotomy.Complexity.MachineListLength
import ImpDichotomy.Reduction.Canonical

/-!
# An actual binary-time pin-removal and canonical-gadget construction

The language, domain enumeration and sparse domain query are fixed program
parameters. Every source constraint is copied with its substituted scope,
the fixed canonical gadget is shifted by the actual declaration count,
and one explicit declaration per domain element is appended. Conflicts
select the zero query. All list work, dynamic pin access, index arithmetic,
and the external parser/writer are included in actual machine certificates.
-/

namespace ImpDichotomy.Complexity.PinRemovalMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k d : ℕ}

def domainConstraint (enumeration : D ≃ Fin k) {Γ : Language D} (c : Constraint Γ D) :
    BinaryInput.Unbounded.ConstraintData :=
  (c.symbol.val, List.ofFn (fun i => (enumeration (c.scope i)).val))

noncomputable def canonicalData (Γ : Language D) (enumeration : D ≃ Fin k) :
    List BinaryInput.Unbounded.ConstraintData :=
  (Reduction.canonicalGadget Γ).constraints.map (domainConstraint enumeration)

def domainTerm (enumeration : D ≃ Fin k) (term : Term D d) : BinaryInput.Unbounded.TermData :=
  (term.coefficient, term.factors.map (fun a => (enumeration a).val))

def queryData (enumeration : D ≃ Fin k) (G : SparsePolynomial D d) : List BinaryInput.Unbounded.TermData :=
  G.terms.map (domainTerm enumeration)

noncomputable def transform (Γ : Language D) (enumeration : D ≃ Fin k) (G : SparsePolynomial D d)
    (pair : BinaryInput.Unbounded.InputData × List (ℕ × D)) : BinaryInput.Unbounded.InputData :=
  let n := pair.1.1.length
  (pair.1.1 ++ List.replicate k (),
    (PinSubstitutionMachine.constraints enumeration (pair.1.2.1, (n, pair.2)) ++
        IndexShiftMachine.constraints (canonicalData Γ enumeration, n),
      if PinConsistencyMachine.check pair.2 then IndexShiftMachine.terms (queryData enumeration G, n) else []))

noncomputable def computableInPolyTime (Γ : Language D) (enumeration : D ≃ Fin k)
    (G : SparsePolynomial D d) :
    TM2ComputableInPolyTime (NumberedPinMachine.encoding (D := D)) UnboundedParserMachine.inputEncoding
      (transform Γ enumeration G) := by
  let eIn := NumberedPinMachine.encoding (D := D)
  let eP := NumberedPinMachine.pinsEncoding (D := D)
  let eDecl := UnboundedParserMachine.declarationEncoding
  let eC := UnboundedParserMachine.constraintListEncoding
  let eT := UnboundedParserMachine.termListEncoding
  let eBody := ProductMachine.encoding eC eT
  have hraw := productFirstTotalComputableInPolyTime UnboundedParserMachine.inputEncoding eP
  have hpins := productSecondTotalComputableInPolyTime UnboundedParserMachine.inputEncoding eP
  have hdecl := MachineComposition.comp hraw (productFirstTotalComputableInPolyTime eDecl eBody)
  have hn := MachineComposition.comp hdecl (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hbody := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime eDecl eBody)
  have hcs := MachineComposition.comp hbody (productFirstTotalComputableInPolyTime eC eT)
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hpins
  have htranslated := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcs hctx)
    (PinSubstitutionMachine.constraintsComputableInPolyTime enumeration)
  have hfixedGadget := constantEncodedComputableInPolyTime eIn eC (canonicalData Γ enumeration)
  have hgadget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfixedGadget hn)
    IndexShiftMachine.constraintsComputableInPolyTime
  have hallcs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htranslated hgadget)
    (FoldMachine.appendComputableInPolyTime UnboundedParserMachine.constraintEncoding)
  have hfixedG := constantEncodedComputableInPolyTime eIn eT (queryData enumeration G)
  have hshiftG := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfixedG hn)
    IndexShiftMachine.termsComputableInPolyTime
  have hcheck := MachineComposition.comp hpins PinConsistencyMachine.computableInPolyTime
  have hzero := constantEncodedComputableInPolyTime eIn eT []
  have hterms := ConditionalMachine.branchComputableInPolyTime eIn eT .separator hcheck hshiftG hzero
  have hnewbody := fanoutComputableInPolyTime ProductMachine.Symbol.separator hallcs hterms
  have hmoredecl := constantEncodedComputableInPolyTime eIn eDecl (List.replicate k ())
  have hnewdecl := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdecl hmoredecl)
    (FoldMachine.appendComputableInPolyTime PrefixParserMachine.unitEncoding)
  simpa only [Function.comp_def, transform] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hnewdecl hnewbody

noncomputable def encodeComputableInPolyTime (Γ : Language D) (enumeration : D ≃ Fin k)
    (G : SparsePolynomial D d) :
    TM2ComputableInPolyTime (NumberedPinMachine.encoding (D := D)) bitsEncoding
      (fun pair => BinaryInput.Unbounded.inputCodec.encode (transform Γ enumeration G pair)) := by
  simpa only [Function.comp_def] using MachineComposition.comp
    (computableInPolyTime Γ enumeration G) UnboundedEncoderMachine.computableInPolyTime

noncomputable def transformEncoded (Γ : Language D) (enumeration : D ≃ Fin k) (G : SparsePolynomial D d)
    (pair : Bits × List (ℕ × D)) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode (transform Γ enumeration G
    ((BinaryInput.Unbounded.inputCodec.decode pair.1).getD ([], ([], [])), pair.2))

noncomputable def encodedComputableInPolyTime (Γ : Language D) (enumeration : D ≃ Fin k)
    (G : SparsePolynomial D d) :
    TM2ComputableInPolyTime (ProductMachine.encoding bitsEncoding (NumberedPinMachine.pinsEncoding (D := D)))
      bitsEncoding (transformEncoded Γ enumeration G) := by
  have hb := productFirstTotalComputableInPolyTime bitsEncoding (NumberedPinMachine.pinsEncoding (D := D))
  have hp := productSecondTotalComputableInPolyTime bitsEncoding (NumberedPinMachine.pinsEncoding (D := D))
  have hd := MachineComposition.comp hb UnboundedParserMachine.decodeComputableInPolyTime
  have hg := MachineComposition.comp hd
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  simpa only [Function.comp_def, transformEncoded] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hp) (encodeComputableInPolyTime Γ enumeration G)

end ImpDichotomy.Complexity.PinRemovalMachine
