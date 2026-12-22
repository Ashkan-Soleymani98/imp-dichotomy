import ImpDichotomy.Complexity.NPVerifierNumberedCSP
import ImpDichotomy.Complexity.MachineIndexedRecipes

/-!
# Fixed arithmetic recipes for the literal verifier tableau constraints

Relation names are constants in the verifier's fixed language. Arithmetic
recipes read row/column indices and dimensions from stacks. Input bits
select only among fixed unary table names.
-/

namespace ImpDichotomy.Complexity.NPVerifierTableau.RawRecipes

open Turing Computability TM2Micro FixedNatExpressionMachine
open scoped Classical

noncomputable def name (tm : FinTM2) (r : TableauCSP.Rule (TableauCSP.Value tm)) : ℕ :=
  (Fintype.equivFin (TableauCSP.Rule (TableauCSP.Value tm)) r).val

def v (i : ℕ) : Expr := .get (.constant i)
def c := Expr.constant
def add := Expr.add
def mul := Expr.multiply
def sub := Expr.subtract

/-- The index prefix has length `depth`; base fields are n,q,H,T,bits. -/
def column (depth : ℕ) (row position : Expr) : Expr :=
  add (add (v (depth+3)) (c 1)) (add (mul row (add (v (depth+2)) (c 1))) position)

noncomputable def controlName (tm : FinTM2) : Expr := c (name tm .control)
noncomputable def columnName (tm : FinTM2) : Expr := c (name tm .column)
noncomputable def stateName (tm : FinTM2) : Expr := c (name tm .stateStep)
noncomputable def blankName (tm : FinTM2) : Expr := c (name tm .blank)
noncomputable def cellName (tm : FinTM2) : Expr :=
  .ifLess (v 0) (c 1) (c (name tm (.cellStep true))) (c (name tm (.cellStep false)))

def controlScope : List Expr := [v 0]
def columnScope : List Expr := [column 2 (v 1) (v 0)]
def stateScope : List Expr := [v 0,column 1 (v 0) (c 0),add (v 0) (c 1)]
def cellScope : List Expr :=
  [v 1,column 2 (v 1) (sub (v 0) (c 1)),column 2 (v 1) (v 0),
    column 2 (v 1) (add (v 0) (c 1)),column 2 (add (v 1) (c 1)) (v 0)]
def boundaryScope : List Expr := [column 1 (v 0) (v 3)]
def initialControlScope : List Expr := [c 0]
def initialColumnScope : List Expr := [column 1 (c 0) (v 0)]
def adjacentScope : List Expr :=
  [column 1 (c 0) (add (add (v 1) (c 1)) (v 0)),
    column 1 (c 0) (add (add (v 1) (c 2)) (v 0))]
def acceptingScope : List Expr := [column 0 (v 3) (c 0)]

variable {verify : Bits × Bits → Bool}

noncomputable def initialName (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : Expr :=
  c (name ht.tm (.unary {Sum.inl (initialControl ht)}))

noncomputable def unaryColumnName (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (R : Finset (PackedColumn ht.tm)) : Expr :=
  c (name ht.tm (.unary (TableauCSP.columnSet ht.tm R)))

noncomputable def allowedName (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : Expr :=
  .ifLess (v 0) (v 1)
    (.ifLess (.get (add (c 5) (v 0))) (c 1)
      (unaryColumnName ht {optionBitColumn ht (some false)})
      (unaryColumnName ht {optionBitColumn ht (some true)}))
    (.ifLess (v 0) (add (v 1) (c 1)) (unaryColumnName ht {separatorColumn ht})
      (.ifLess (v 0) (add (add (v 1) (v 2)) (c 1))
        (unaryColumnName ht (certificateAllowed ht))
        (unaryColumnName ht {inputColumn ht.tm none})))

noncomputable def adjacentName (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : Expr :=
  c (name ht.tm (.binary (TableauCSP.columnPairs ht.tm (certificateAdjacent ht))))

noncomputable def acceptingName (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : Expr :=
  unaryColumnName ht (TableauCSP.accepting ht.tm (ht.outputAlphabet.symm true))

def context (x : Bits) (q H T : ℕ) : List ℕ :=
  [x.length,q,H,T] ++ x.map (fun b => if b then 1 else 0)

theorem column_eval (depth : ℕ) (indices : List ℕ) (hdepth : indices.length=depth)
    (x : Bits) (q H T : ℕ) (row pos : Expr) :
    (column depth row pos).eval (indices++context x q H T) =
      (T+1)+row.eval (indices++context x q H T)*(H+1)+pos.eval (indices++context x q H T) := by
  simp [column,add,mul,c,Expr.eval,v,context,List.getElem?_append,hdepth,Nat.add_assoc]

theorem erase_renamed_atom (tm : FinTM2) {X : Type} {n : ℕ}
    (ρ : X → Fin n) (r : TableauCSP.Rule (TableauCSP.Value tm)) (sc : Fin (TableauCSP.arity r) → X) :
    BinaryInput.Unbounded.eraseConstraint ((TableauCSP.atom tm r sc).renameVariables ρ) =
      (name tm r,List.ofFn (fun j => (ρ (sc j)).val)) := by
  apply Prod.ext
  · rfl
  · apply List.ext_getElem
    · simp [BinaryInput.Unbounded.eraseConstraint,Constraint.renameVariables,TableauCSP.atom,
        Algorithm.NumberedSingletons.numberedConstraint,TableauCSP.language,
        Algorithm.NumberedSingletons.numberedLanguage]
    · intro i hi hj
      simp [BinaryInput.Unbounded.eraseConstraint,Constraint.renameVariables,TableauCSP.atom,
        Algorithm.NumberedSingletons.numberedConstraint,Function.comp_def]

end ImpDichotomy.Complexity.NPVerifierTableau.RawRecipes
