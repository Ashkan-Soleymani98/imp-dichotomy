import ImpDichotomy.Complexity.NPVerifierStructuralWriterCorrectness

/-! # Exact agreement of the writer's initial, certificate and accepting atoms -/

namespace ImpDichotomy.Complexity.NPVerifierTableau.RawRecipes

open Turing Computability TM2Micro FixedNatExpressionMachine
open scoped Classical

variable {verify : Bits × Bits → Bool}

theorem initial_atom_exact (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x : Bits) (q H T : ℕ) :
    eraseNumbered ht.tm H T
      ⟨[TableauCSP.atom ht.tm (.unary {Sum.inl (initialControl ht)}) ![TableauCSP.stateVar 0]]⟩ =
      [constraint (initialName ht) initialControlScope (context x q H T)] := by
  simp only [eraseNumbered,Instance.renameVariables,List.map_cons,List.map_nil,erase_renamed_atom]
  simp [constraint,scope,initialName,initialControlScope,c,Expr.eval]

theorem allowed_family_exact (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x : Bits) (q H T : ℕ) :
    eraseNumbered ht.tm H T (TableauCSP.family (fun i : Fin (H+1) =>
      TableauCSP.atom ht.tm (.unary (TableauCSP.columnSet ht.tm (allowedColumns ht x q H i)))
        ![TableauCSP.columnVar 0 i])) =
    (List.range (H+1)).map (fun i => constraint (allowedName ht) initialColumnScope (i::context x q H T)) := by
  apply erase_family
  intro i
  dsimp only [Function.comp_def]
  rw [erase_renamed_atom]
  simp only [constraint,allowedName_eval]
  simp [scope,initialColumnScope,column,c,add,mul,v,Expr.eval,context,Nat.add_assoc]

theorem adjacent_family_exact (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x : Bits) (q H T : ℕ) (hH : x.length+q+1 ≤ H) :
    eraseNumbered ht.tm H T
      ⟨(certificatePairs x.length q H hH).map (fun p => TableauCSP.atom ht.tm
        (.binary (TableauCSP.columnPairs ht.tm (certificateAdjacent ht)))
        ![TableauCSP.columnVar 0 p.1,TableauCSP.columnVar 0 p.2])⟩ =
    (List.range (q-1)).map (fun i => constraint (adjacentName ht) adjacentScope (i::context x q H T)) := by
  simp only [certificatePairs,List.map_ofFn]
  apply erase_family
  intro i
  dsimp only [Function.comp_def]
  rw [erase_renamed_atom]
  simp [constraint,scope,adjacentName,adjacentScope,column,c,add,mul,v,Expr.eval,context,Nat.add_assoc]

theorem accepting_atom_exact (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x : Bits) (q H T : ℕ) :
    eraseNumbered ht.tm H T
      ⟨[TableauCSP.atom ht.tm
        (.unary (TableauCSP.columnSet ht.tm (TableauCSP.accepting ht.tm (ht.outputAlphabet.symm true))))
        ![TableauCSP.columnVar (Fin.last T) 0]]⟩ =
      [constraint (acceptingName ht) acceptingScope (context x q H T)] := by
  simp only [eraseNumbered,Instance.renameVariables,List.map_cons,List.map_nil,erase_renamed_atom]
  simp [constraint,scope,acceptingName,acceptingScope,unaryColumnName,column,c,add,mul,v,Expr.eval,
    context,Nat.add_assoc]

end ImpDichotomy.Complexity.NPVerifierTableau.RawRecipes
