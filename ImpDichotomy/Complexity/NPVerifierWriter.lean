import ImpDichotomy.Complexity.NPVerifierRawRecipes
import ImpDichotomy.Complexity.MachinePolynomialContext
import ImpDichotomy.Complexity.MachineMarkerTail
import ImpDichotomy.Complexity.MachineUnboundedEncoder

/-!
# The actual polynomial-time binary verifier-tableau writer

All clock loops consume polynomially many explicit markers generated from
the input. Fixed arithmetic recipes compute each binary scope. No tableau,
assignment, accepting run, or certificate is supplied to the program.
Agreement with the typed numbered CSP is proved separately.
-/

namespace ImpDichotomy.Complexity.NPVerifierTableau.Writer

open Turing Computability MachineComposition FixedNatExpressionMachine RawRecipes
open scoped Classical

variable {verify : Bits × Bits → Bool}

noncomputable def marker (p : Polynomial ℕ) (x : Bits) : List Unit :=
  PolynomialMarkerMachine.markers p (x.map (fun _ => ()))

noncomputable def contextPolynomials (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : List (Polynomial ℕ) :=
  [Polynomial.X,q,heightPolynomial q ht,microClockPolynomial q ht]

noncomputable def numericContext (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) : List ℕ :=
  PolynomialContextMachine.context (contextPolynomials q ht) x

theorem numericContext_eq (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    numericContext q ht x = RawRecipes.context x (q.eval x.length)
      (height q ht x.length) (microClock q ht x.length) := by
  simp [numericContext,contextPolynomials,PolynomialContextMachine.context,PolynomialContextMachine.values,
    PolynomialContextMachine.bitValue,RawRecipes.context,height_eq_eval,microClock_eq_eval]

noncomputable def oneDimensional (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (p : Polynomial ℕ) (name : Expr) (recipe : List Expr) (x : Bits) :
    List BinaryInput.Unbounded.ConstraintData :=
  IndexedRecipeMachine.indexed name recipe (marker p x,numericContext q ht x)

noncomputable def twoDimensional (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (rows columns : Polynomial ℕ) (name : Expr) (recipe : List Expr) (x : Bits) :
    List BinaryInput.Unbounded.ConstraintData :=
  IndexedRecipeMachine.grid name recipe (marker rows x,(marker columns x,numericContext q ht x))

noncomputable def adjacency (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    List BinaryInput.Unbounded.ConstraintData :=
  IndexedRecipeMachine.indexed (adjacentName ht) adjacentScope ((marker q x).tail,numericContext q ht x)

noncomputable def emit (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (name : Expr) (recipe : List Expr) (x : Bits) : List BinaryInput.Unbounded.ConstraintData :=
  [constraint name recipe (numericContext q ht x)]

noncomputable def constraints (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    List BinaryInput.Unbounded.ConstraintData :=
  oneDimensional q ht (microClockPolynomial q ht+1) (controlName ht.tm) controlScope x ++
  (twoDimensional q ht (microClockPolynomial q ht+1) (heightPolynomial q ht+1)
    (columnName ht.tm) columnScope x ++
  (oneDimensional q ht (microClockPolynomial q ht) (stateName ht.tm) stateScope x ++
  (twoDimensional q ht (microClockPolynomial q ht) (heightPolynomial q ht)
    (cellName ht.tm) cellScope x ++
  (oneDimensional q ht (microClockPolynomial q ht+1) (blankName ht.tm) boundaryScope x ++
  (emit q ht (initialName ht) initialControlScope x ++
  (oneDimensional q ht (heightPolynomial q ht+1) (allowedName ht) initialColumnScope x ++
  (adjacency q ht x ++ emit q ht (acceptingName ht) acceptingScope x)))))))

noncomputable def raw (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    BinaryInput.Unbounded.InputData :=
  (marker (variablePolynomial q ht) x,(constraints q ht x,[]))

noncomputable def map (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode (raw q ht x)

noncomputable def oneDimensionalComputableInPolyTime (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (p : Polynomial ℕ) (name : Expr) (recipe : List Expr) :
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.constraintListEncoding
      (oneDimensional q ht p name recipe) :=
  MachineComposition.comp (fanoutComputableInPolyTime false
    (PolynomialMarkerMachine.onWordComputableInPolyTime p)
    (PolynomialContextMachine.contextComputableInPolyTime (contextPolynomials q ht)))
    (IndexedRecipeMachine.computableInPolyTime name recipe)

noncomputable def twoDimensionalComputableInPolyTime (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (rows columns : Polynomial ℕ) (name : Expr) (recipe : List Expr) :
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.constraintListEncoding
      (twoDimensional q ht rows columns name recipe) :=
  MachineComposition.comp (fanoutComputableInPolyTime false
    (PolynomialMarkerMachine.onWordComputableInPolyTime rows)
    (fanoutComputableInPolyTime false (PolynomialMarkerMachine.onWordComputableInPolyTime columns)
      (PolynomialContextMachine.contextComputableInPolyTime (contextPolynomials q ht))))
    (IndexedRecipeMachine.gridComputableInPolyTime name recipe)

noncomputable def adjacencyComputableInPolyTime (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) :
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.constraintListEncoding (adjacency q ht) :=
  MachineComposition.comp (fanoutComputableInPolyTime false
    (MachineComposition.comp (PolynomialMarkerMachine.onWordComputableInPolyTime q)
      MarkerTailMachine.computableInPolyTime)
    (PolynomialContextMachine.contextComputableInPolyTime (contextPolynomials q ht)))
    (IndexedRecipeMachine.computableInPolyTime (adjacentName ht) adjacentScope)

noncomputable def emitComputableInPolyTime (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (name : Expr) (recipe : List Expr) :
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.constraintListEncoding (emit q ht name recipe) :=
  MachineComposition.comp
    (MachineComposition.comp (PolynomialContextMachine.contextComputableInPolyTime (contextPolynomials q ht))
      (constraintComputableInPolyTime name recipe))
    (FoldMachine.singletonComputableInPolyTime UnboundedParserMachine.constraintEncoding)

noncomputable def appendComputableInPolyTime {f g : Bits → List BinaryInput.Unbounded.ConstraintData}
    (hf : TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.constraintListEncoding f)
    (hg : TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.constraintListEncoding g) :
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.constraintListEncoding (fun x => f x ++ g x) :=
  MachineComposition.comp (fanoutComputableInPolyTime false hf hg)
    (FoldMachine.appendComputableInPolyTime UnboundedParserMachine.constraintEncoding)

noncomputable def constraintsComputableInPolyTime (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) :
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.constraintListEncoding (constraints q ht) :=
  appendComputableInPolyTime (oneDimensionalComputableInPolyTime q ht _ _ _)
  (appendComputableInPolyTime (twoDimensionalComputableInPolyTime q ht _ _ _ _)
  (appendComputableInPolyTime (oneDimensionalComputableInPolyTime q ht _ _ _)
  (appendComputableInPolyTime (twoDimensionalComputableInPolyTime q ht _ _ _ _)
  (appendComputableInPolyTime (oneDimensionalComputableInPolyTime q ht _ _ _)
  (appendComputableInPolyTime (emitComputableInPolyTime q ht _ _)
  (appendComputableInPolyTime (oneDimensionalComputableInPolyTime q ht _ _ _)
  (appendComputableInPolyTime (adjacencyComputableInPolyTime q ht) (emitComputableInPolyTime q ht _ _))))))))

noncomputable def rawComputableInPolyTime (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) :
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.inputEncoding (raw q ht) :=
  fanoutComputableInPolyTime false (PolynomialMarkerMachine.onWordComputableInPolyTime (variablePolynomial q ht))
    (fanoutComputableInPolyTime false (constraintsComputableInPolyTime q ht)
      (constantEncodedComputableInPolyTime bitsEncoding UnboundedParserMachine.termListEncoding []))

noncomputable def computableInPolyTime (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map q ht) :=
  MachineComposition.comp (rawComputableInPolyTime q ht) UnboundedEncoderMachine.computableInPolyTime

end ImpDichotomy.Complexity.NPVerifierTableau.Writer
