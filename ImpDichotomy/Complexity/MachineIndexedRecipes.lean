import ImpDichotomy.Complexity.MachinePolynomialMarkers
import ImpDichotomy.Complexity.MachineFixedNatExpressions

/-! # Actual explicit-list loops for fixed constraint recipes -/

namespace ImpDichotomy.Complexity.IndexedRecipeMachine

open Turing Computability MachineComposition FixedNatExpressionMachine

def withIndex (p : Unit × (ℕ × List ℕ)) : List ℕ := p.2.1::p.2.2

noncomputable def withIndexComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding PrefixParserMachine.unitEncoding
        (ProductMachine.encoding finEncodingNatBool contextEncoding)) contextEncoding withIndex := by
  have h := productSecondTotalComputableInPolyTime PrefixParserMachine.unitEncoding
    (ProductMachine.encoding finEncodingNatBool contextEncoding)
  have hi := MachineComposition.comp h (productFirstTotalComputableInPolyTime finEncodingNatBool contextEncoding)
  have hc := MachineComposition.comp h (productSecondTotalComputableInPolyTime finEncodingNatBool contextEncoding)
  have hs := MachineComposition.comp hi (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  simpa only [Function.comp_def,withIndex,List.singleton_append] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hc)
    (FoldMachine.appendComputableInPolyTime finEncodingNatBool)

def indexed (name : Expr) (recipe : List Expr) (p : List Unit × List ℕ) :
    List BinaryInput.Unbounded.ConstraintData :=
  IndexedContextMapMachine.mapFrom (fun a => constraint name recipe (withIndex a)) p.2 0 p.1

noncomputable def computableInPolyTime (name : Expr) (recipe : List Expr) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding PolynomialMarkerMachine.encoding contextEncoding)
      UnboundedParserMachine.constraintListEncoding (indexed name recipe) :=
  IndexedContextMapMachine.computableInPolyTime PrefixParserMachine.unitEncoding
    UnboundedParserMachine.constraintEncoding contextEncoding _
    (MachineComposition.comp withIndexComputableInPolyTime (constraintComputableInPolyTime name recipe))

theorem mapFrom_eq_range' (name : Expr) (recipe : List Expr) (xs : List Unit) (ctx : List ℕ) (start : ℕ) :
    IndexedContextMapMachine.mapFrom (fun a => constraint name recipe (withIndex a)) ctx start xs =
      (List.range' start xs.length).map (fun i => constraint name recipe (i::ctx)) := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih =>
    cases a
    simpa only [IndexedContextMapMachine.mapFrom,List.length_cons,List.range'_succ,List.map_cons,withIndex]
      using congrArg (List.cons (constraint name recipe (start::ctx))) (ih (start+1))

theorem indexed_eq_range (name : Expr) (recipe : List Expr) (xs : List Unit) (ctx : List ℕ) :
    indexed name recipe (xs,ctx) = (List.range xs.length).map (fun i => constraint name recipe (i::ctx)) := by
  rw [indexed,mapFrom_eq_range',List.range_eq_range']

theorem unit_mapFrom_eq_range' {B C : Type} (f : Unit × (ℕ × C) → B)
    (xs : List Unit) (ctx : C) (start : ℕ) :
    IndexedContextMapMachine.mapFrom f ctx start xs =
      (List.range' start xs.length).map (fun i => f ((),(i,ctx))) := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih =>
    cases a
    simpa only [IndexedContextMapMachine.mapFrom,List.length_cons,List.range'_succ,List.map_cons]
      using congrArg (List.cons (f ((),(start,ctx)))) (ih (start+1))

abbrev gridContextEncoding := ProductMachine.encoding PolynomialMarkerMachine.encoding contextEncoding

def gridRowArgument (p : Unit × (ℕ × (List Unit × List ℕ))) : List Unit × List ℕ :=
  (p.2.2.1,p.2.1::p.2.2.2)

noncomputable def gridRowArgumentComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding PrefixParserMachine.unitEncoding
        (ProductMachine.encoding finEncodingNatBool gridContextEncoding))
      (ProductMachine.encoding PolynomialMarkerMachine.encoding contextEncoding) gridRowArgument := by
  have hp := productSecondTotalComputableInPolyTime PrefixParserMachine.unitEncoding
    (ProductMachine.encoding finEncodingNatBool gridContextEncoding)
  have hi := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool gridContextEncoding)
  have hc := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool gridContextEncoding)
  have hl := MachineComposition.comp hc (productFirstTotalComputableInPolyTime PolynomialMarkerMachine.encoding contextEncoding)
  have hn := MachineComposition.comp hc (productSecondTotalComputableInPolyTime PolynomialMarkerMachine.encoding contextEncoding)
  have hs := MachineComposition.comp hi (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have hcons := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hn)
    (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
  simpa only [Function.comp_def,gridRowArgument,List.singleton_append] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hcons

def grid (name : Expr) (recipe : List Expr) (p : List Unit × (List Unit × List ℕ)) :
    List BinaryInput.Unbounded.ConstraintData :=
  (IndexedContextMapMachine.mapFrom
    (fun a => indexed name recipe (gridRowArgument a)) p.2 0 p.1).flatten

noncomputable def gridComputableInPolyTime (name : Expr) (recipe : List Expr) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding PolynomialMarkerMachine.encoding gridContextEncoding)
      UnboundedParserMachine.constraintListEncoding (grid name recipe) := by
  have hrow := MachineComposition.comp gridRowArgumentComputableInPolyTime (computableInPolyTime name recipe)
  have hm := IndexedContextMapMachine.computableInPolyTime PrefixParserMachine.unitEncoding
    UnboundedParserMachine.constraintListEncoding gridContextEncoding _ hrow
  simpa only [Function.comp_def,grid] using MachineComposition.comp hm
    (ListFlattenMachine.computableInPolyTime UnboundedParserMachine.constraintEncoding)

theorem grid_eq_ranges (name : Expr) (recipe : List Expr) (rows columns : List Unit) (ctx : List ℕ) :
    grid name recipe (rows,(columns,ctx)) = (List.range rows.length).flatMap
      (fun row => (List.range columns.length).map (fun col => constraint name recipe (col::row::ctx))) := by
  rw [grid,unit_mapFrom_eq_range',← List.range_eq_range']
  simp only [gridRowArgument,indexed_eq_range,List.flatMap_def]

end ImpDichotomy.Complexity.IndexedRecipeMachine
