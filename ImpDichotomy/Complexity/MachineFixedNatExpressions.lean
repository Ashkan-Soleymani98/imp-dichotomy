import ImpDichotomy.Complexity.MachineBlockScopes
import ImpDichotomy.Complexity.MachineConditional

/-!
# Compiling fixed arithmetic recipes over stack-held binary data

The expression is fixed program data, while the entire context list and
every dynamically computed lookup index remain ordinary machine input.
All arithmetic, lookups, copying and branching have actual TM2 bounds.
-/

namespace ImpDichotomy.Complexity.FixedNatExpressionMachine

open Turing Computability MachineComposition

inductive Expr
  | constant (n : ℕ)
  | get (index : Expr)
  | add (a b : Expr)
  | subtract (a b : Expr)
  | multiply (a b : Expr)
  | ifLess (a b yes no : Expr)
  deriving DecidableEq

def Expr.eval : Expr → List ℕ → ℕ
  | .constant n, _ => n
  | .get i, xs => xs[i.eval xs]?.getD 0
  | .add a b, xs => a.eval xs + b.eval xs
  | .subtract a b, xs => a.eval xs - b.eval xs
  | .multiply a b, xs => a.eval xs * b.eval xs
  | .ifLess a b yes no, xs => if a.eval xs < b.eval xs then yes.eval xs else no.eval xs

abbrev contextEncoding := UnboundedParserMachine.natListEncoding

noncomputable def Expr.computableInPolyTime : (e : Expr) →
    TM2ComputableInPolyTime contextEncoding finEncodingNatBool e.eval
  | .constant n => constantEncodedComputableInPolyTime contextEncoding finEncodingNatBool n
  | .get i => by
    have harg := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
      (idComputableInPolyTime contextEncoding) i.computableInPolyTime
    have hget := MachineComposition.comp harg (ListIndexMachine.computableInPolyTime finEncodingNatBool)
    simpa only [Function.comp_def,Expr.eval] using MachineComposition.comp hget
      (optionGetDComputableInPolyTime finEncodingNatBool 0)
  | .add a b => by
    have harg := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
      a.computableInPolyTime b.computableInPolyTime
    simpa only [Function.comp_def,Expr.eval] using MachineComposition.comp harg
      (MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime)
  | .subtract a b => by
    have harg := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
      a.computableInPolyTime b.computableInPolyTime
    simpa only [Function.comp_def,Expr.eval] using MachineComposition.comp harg
      (MachineComposition.comp RawFractionMachine.natPairAdapter natSubtractionComputableInPolyTime)
  | .multiply a b => by
    have harg := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
      a.computableInPolyTime b.computableInPolyTime
    simpa only [Function.comp_def,Expr.eval] using MachineComposition.comp harg
      (MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime)
  | .ifLess a b yes no => by
    have harg := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
      a.computableInPolyTime b.computableInPolyTime
    have htest := MachineComposition.comp harg
      (MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime)
    simpa only [Function.comp_def,Expr.eval,Bool.decide_iff] using
      ConditionalMachine.branchComputableInPolyTime contextEncoding finEncodingNatBool
        FoldMachine.ListSymbol.separator htest yes.computableInPolyTime no.computableInPolyTime

def scope (recipe : List Expr) (context : List ℕ) : List ℕ := recipe.map (fun e => e.eval context)

noncomputable def scopeComputableInPolyTime : (recipe : List Expr) →
    TM2ComputableInPolyTime contextEncoding UnboundedParserMachine.natListEncoding (scope recipe)
  | [] => constantEncodedComputableInPolyTime contextEncoding UnboundedParserMachine.natListEncoding []
  | e::recipe => by
    have hfirst := MachineComposition.comp e.computableInPolyTime
      (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
    have h := MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
      hfirst (scopeComputableInPolyTime recipe)) (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
    simpa only [Function.comp_def,scope,List.map_cons,List.singleton_append] using h

def constraint (name : Expr) (recipe : List Expr) (context : List ℕ) :
    BinaryInput.Unbounded.ConstraintData := (name.eval context,scope recipe context)

noncomputable def constraintComputableInPolyTime (name : Expr) (recipe : List Expr) :
    TM2ComputableInPolyTime contextEncoding UnboundedParserMachine.constraintEncoding (constraint name recipe) :=
  fanoutComputableInPolyTime FoldMachine.ListSymbol.separator name.computableInPolyTime
    (scopeComputableInPolyTime recipe)

end ImpDichotomy.Complexity.FixedNatExpressionMachine
