import ImpDichotomy.Complexity.MachinePPBoundary

/-!
# Actual polynomial-time raw pp-gadget expansion

The indexed outer scan keeps the complete original instance as stack
context. It recomputes each prefix offset from explicit gadget declarations;
thus no unproved bound on a growing offset accumulator is needed. Each
child constraint and each boundary equality is written by actual checked
list, binary arithmetic and finite dictionary programs. The resulting
certificate applies to all raw inputs, including unrecognized names.
-/

namespace ImpDichotomy.Complexity.PPExpansionMachine

open Turing Computability MachineComposition

def copy {b : ℕ} (table : Fin b → Block) (equalityName : ℕ)
    (pair : BinaryInput.Unbounded.ConstraintData × ℕ) : List BinaryInput.Unbounded.ConstraintData :=
  let gadget := block table pair.1.1
  IndexShiftMachine.constraints (gadget.2.1, pair.2) ++
    boundary equalityName (gadget.2.2, (pair.1.2, pair.2))

noncomputable def copyComputableInPolyTime {b : ℕ} (table : Fin b → Block) (equalityName : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding UnboundedParserMachine.constraintEncoding finEncodingNatBool)
      UnboundedParserMachine.constraintListEncoding (copy table equalityName) := by
  let ec := UnboundedParserMachine.constraintEncoding
  let el := UnboundedParserMachine.constraintListEncoding
  let es := UnboundedParserMachine.natListEncoding
  have hc := productFirstTotalComputableInPolyTime ec finEncodingNatBool
  have ho := productSecondTotalComputableInPolyTime ec finEncodingNatBool
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool es)
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool es)
  have hb := MachineComposition.comp hn (blockComputableInPolyTime table)
  have hbody := MachineComposition.comp hb (productSecondTotalComputableInPolyTime
    UnboundedParserMachine.declarationEncoding (ProductMachine.encoding el es))
  have hchildren := MachineComposition.comp hbody (productFirstTotalComputableInPolyTime el es)
  have hfree := MachineComposition.comp hbody (productSecondTotalComputableInPolyTime el es)
  have hshift := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hchildren ho)
    IndexShiftMachine.constraintsComputableInPolyTime
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hs ho
  have hedges := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfree hctx)
    (boundaryComputableInPolyTime equalityName)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hshift hedges)
    (FoldMachine.appendComputableInPolyTime ec)

def indexedCopy {b : ℕ} (table : Fin b → Block) (equalityName : ℕ)
    (pair : BinaryInput.Unbounded.ConstraintData × (ℕ × Context)) : List BinaryInput.Unbounded.ConstraintData :=
  copy table equalityName (pair.1, offset table pair.2)

noncomputable def indexedCopyComputableInPolyTime {b : ℕ} (table : Fin b → Block) (equalityName : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding UnboundedParserMachine.constraintEncoding
        (ProductMachine.encoding finEncodingNatBool contextEncoding))
      UnboundedParserMachine.constraintListEncoding (indexedCopy table equalityName) := by
  let ei := ProductMachine.encoding finEncodingNatBool contextEncoding
  have hc := productFirstTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding ei
  have hi := productSecondTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding ei
  have ho := MachineComposition.comp hi (offsetComputableInPolyTime table)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc ho)
    (copyComputableInPolyTime table equalityName)

def expandedConstraints {b : ℕ} (table : Fin b → Block) (equalityName : ℕ)
    (pair : List BinaryInput.Unbounded.ConstraintData × ℕ) : List BinaryInput.Unbounded.ConstraintData :=
  (IndexedContextMapMachine.mapFrom (indexedCopy table equalityName) (pair.2, pair.1) 0 pair.1).flatten

noncomputable def constraintsComputableInPolyTime {b : ℕ} (table : Fin b → Block) (equalityName : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding finEncodingNatBool)
      UnboundedParserMachine.constraintListEncoding (expandedConstraints table equalityName) := by
  let el := UnboundedParserMachine.constraintListEncoding
  have hcs := productFirstTotalComputableInPolyTime el finEncodingNatBool
  have hn := productSecondTotalComputableInPolyTime el finEncodingNatBool
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hcs
  have hinput := fanoutComputableInPolyTime ProductMachine.Symbol.separator hcs hctx
  have hm := MachineComposition.comp hinput
    (IndexedContextMapMachine.computableInPolyTime UnboundedParserMachine.constraintEncoding el contextEncoding
      (indexedCopy table equalityName) (indexedCopyComputableInPolyTime table equalityName))
  exact MachineComposition.comp hm (ListFlattenMachine.computableInPolyTime UnboundedParserMachine.constraintEncoding)

def transform {b : ℕ} (table : Fin b → Block) (equalityName : ℕ)
    (raw : BinaryInput.Unbounded.InputData) : BinaryInput.Unbounded.InputData :=
  (raw.1 ++ extraDeclarations table raw.2.1,
    (expandedConstraints table equalityName (raw.2.1, raw.1.length), []))

noncomputable def computableInPolyTime {b : ℕ} (table : Fin b → Block) (equalityName : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding UnboundedParserMachine.inputEncoding
      (transform table equalityName) := by
  let ein := UnboundedParserMachine.inputEncoding
  let ed := UnboundedParserMachine.declarationEncoding
  let ec := UnboundedParserMachine.constraintListEncoding
  let et := UnboundedParserMachine.termListEncoding
  have hd := productFirstTotalComputableInPolyTime ed (ProductMachine.encoding ec et)
  have hb := productSecondTotalComputableInPolyTime ed (ProductMachine.encoding ec et)
  have hc := MachineComposition.comp hb (productFirstTotalComputableInPolyTime ec et)
  have he := MachineComposition.comp hc (extrasComputableInPolyTime table)
  have hdecls := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd he)
    (FoldMachine.appendComputableInPolyTime PrefixParserMachine.unitEncoding)
  have hn := MachineComposition.comp hd (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hcs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hn)
    (constraintsComputableInPolyTime table equalityName)
  have hz := constantEncodedComputableInPolyTime ein et []
  have hbody := fanoutComputableInPolyTime ProductMachine.Symbol.separator hcs hz
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hdecls hbody

end ImpDichotomy.Complexity.PPExpansionMachine
