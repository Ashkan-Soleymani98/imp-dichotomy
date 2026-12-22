import ImpDichotomy.Complexity.HomogeneousMonomialCorrectness
import ImpDichotomy.Complexity.MachineFiniteDataLookup
import ImpDichotomy.Complexity.MachineIndexShift
import ImpDichotomy.Complexity.MachineUnboundedParser
import ImpDichotomy.Complexity.MachineHomogeneousScaling

/-! # Actual numbered table and ADD/NZ constraint writers for Supplement E -/

namespace ImpDichotomy.Complexity.HomogeneousTableMachine

open Turing Computability MachineComposition Reduction.Homogeneous

variable {D : Type} [Fintype D]

noncomputable def tag (Γ : Language D) (d : ℕ) (s : TableSymbol Γ d) : ℕ :=
  (Fintype.equivFin (TableSymbol Γ d) s).val

abbrev scopeEncoding := UnboundedParserMachine.natListEncoding
abbrev constraintEncoding := UnboundedParserMachine.constraintEncoding
abbrev constraintsEncoding := UnboundedParserMachine.constraintListEncoding

def scaledScope (xs : List ℕ) : List ℕ := 1::IndexShiftMachine.indices (xs,2)

noncomputable def scaledScopeComputableInPolyTime : TM2ComputableInPolyTime scopeEncoding scopeEncoding scaledScope := by
  have hshift:=MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime scopeEncoding) (constantEncodedComputableInPolyTime scopeEncoding finEncodingNatBool 2))
    IndexShiftMachine.indicesComputableInPolyTime
  have hprefix:=constantEncodedComputableInPolyTime scopeEncoding scopeEncoding [1]
  simpa only [Function.comp_def,scaledScope,List.singleton_append] using MachineComposition.comp
    (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hprefix hshift) (FoldMachine.appendComputableInPolyTime finEncodingNatBool)

noncomputable def originalName (Γ : Language D) (d : ℕ) : ℕ → ℕ :=
  FiniteDataLookupMachine.lookup (fun i : Fin Γ.relationCount => tag Γ d (.inl (.inr i))) 0

noncomputable def originalNameComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime finEncodingNatBool finEncodingNatBool (originalName Γ d) :=
  FiniteDataLookupMachine.computableInPolyTime finEncodingNatBool false _ 0

theorem originalName_symbol (Γ : Language D) (d : ℕ) (i : Fin Γ.relationCount) :
    originalName Γ d i.val=tag Γ d (.inl (.inr i)) := FiniteDataLookupMachine.lookup_name _ _ i

noncomputable def original (Γ : Language D) (d : ℕ) (c : BinaryInput.Unbounded.ConstraintData) :
    BinaryInput.Unbounded.ConstraintData := (originalName Γ d c.1,scaledScope c.2)

noncomputable def originalComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime constraintEncoding constraintEncoding (original Γ d) := by
  have h:=fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (MachineComposition.comp (productFirstTotalComputableInPolyTime finEncodingNatBool scopeEncoding) (originalNameComputableInPolyTime Γ d))
    (MachineComposition.comp (productSecondTotalComputableInPolyTime finEncodingNatBool scopeEncoding) scaledScopeComputableInPolyTime)
  simpa only [Function.comp_def,original] using h

def rowScope (r : ℕ × ℕ × ℕ) : List ℕ := [r.1,r.2.1,r.2.2]

noncomputable def rowScopeComputableInPolyTime :
    TM2ComputableInPolyTime HomogeneousAdditionChainMachine.rowEncoding scopeEncoding rowScope := by
  have ha:=productFirstTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  have hbc:=productSecondTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  have hb:=MachineComposition.comp hbc (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hc:=MachineComposition.comp hbc (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hla:=MachineComposition.comp ha (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have hlb:=MachineComposition.comp hb (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have hlc:=MachineComposition.comp hc (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have hab:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hla hlb)
    (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
  simpa only [Function.comp_def,rowScope,List.singleton_append,List.cons_append,List.nil_append] using
    MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hab hlc) (FoldMachine.appendComputableInPolyTime finEncodingNatBool)

noncomputable def addition (Γ : Language D) (d : ℕ) (r : ℕ × ℕ × ℕ) : BinaryInput.Unbounded.ConstraintData :=
  (tag Γ d (.inr (.inr false)),rowScope r)

noncomputable def additionComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime HomogeneousAdditionChainMachine.rowEncoding constraintEncoding (addition Γ d) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime HomogeneousAdditionChainMachine.rowEncoding finEncodingNatBool (tag Γ d (.inr (.inr false)))) rowScopeComputableInPolyTime

noncomputable def additions (Γ : Language D) (d : ℕ) (rs : List (ℕ × ℕ × ℕ)) : List BinaryInput.Unbounded.ConstraintData := rs.map (addition Γ d)

noncomputable def additionsComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime HomogeneousAdditionChainMachine.rowsEncoding constraintsEncoding (additions Γ d) :=
  encodedListMapComputableInPolyTime HomogeneousAdditionChainMachine.rowEncoding constraintEncoding (addition Γ d) (additionComputableInPolyTime Γ d)

noncomputable def nonzero (Γ : Language D) (d : ℕ) (out : ℕ) : BinaryInput.Unbounded.ConstraintData := (tag Γ d (.inr (.inr true)),[out])

noncomputable def nonzeroComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime finEncodingNatBool constraintEncoding (nonzero Γ d) :=
  fanoutComputableInPolyTime false
    (constantEncodedComputableInPolyTime finEncodingNatBool finEncodingNatBool (tag Γ d (.inr (.inr true))))
    (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)

noncomputable def monomialTag (Γ : Language D) (d : ℕ) : Option (MonomialShape d) → ℕ
  | none => 0
  | some s => tag Γ d (.inr (.inl s))

noncomputable def monomialInputEncoding (d : ℕ) := ProductMachine.encoding (HomogeneousMonomialMachine.outputEncoding d) finEncodingNatBool

noncomputable def monomial (Γ : Language D) (d : ℕ) (data : (Option (MonomialShape d) × List ℕ) × ℕ) : List BinaryInput.Unbounded.ConstraintData :=
  if data.1.1.isSome then [(monomialTag Γ d data.1.1,scaledScope data.1.2++[data.2])] else []

noncomputable def monomialComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime (monomialInputEncoding d) constraintsEncoding (monomial Γ d) := by
  let es:=singletonEncoding (Option (MonomialShape d))
  let em:=HomogeneousMonomialMachine.outputEncoding d
  have hm:=productFirstTotalComputableInPolyTime em finEncodingNatBool
  have ho:=productSecondTotalComputableInPolyTime em finEncodingNatBool
  have hshape:=MachineComposition.comp hm (productFirstTotalComputableInPolyTime es scopeEncoding)
  have hscope:=MachineComposition.comp hm (productSecondTotalComputableInPolyTime es scopeEncoding)
  have htag:=MachineComposition.comp hshape (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (monomialTag Γ d))
  have htest:=MachineComposition.comp hshape (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (Option.isSome : Option (MonomialShape d) → Bool))
  have hscaled:=MachineComposition.comp hscope scaledScopeComputableInPolyTime
  have hlast:=MachineComposition.comp ho (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have hfull:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hscaled hlast)
    (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
  have hc:=fanoutComputableInPolyTime ProductMachine.Symbol.separator htag hfull
  have hsome:=MachineComposition.comp hc (FoldMachine.singletonComputableInPolyTime constraintEncoding)
  exact ConditionalMachine.branchComputableInPolyTime (monomialInputEncoding d) constraintsEncoding .separator htest hsome
    (constantEncodedComputableInPolyTime (monomialInputEncoding d) constraintsEncoding [])

theorem monomial_none (Γ : Language D) (d : ℕ) (scope : List ℕ) (out : ℕ) :
    monomial Γ d ((none,scope),out)=[] := rfl

theorem monomial_some (Γ : Language D) (d : ℕ) (s : MonomialShape d) (scope : List ℕ) (out : ℕ) :
    monomial Γ d ((some s,scope),out)=[(tag Γ d (.inr (.inl s)),1::(IndexShiftMachine.indices (scope,2)++[out]))] := rfl

end ImpDichotomy.Complexity.HomogeneousTableMachine
