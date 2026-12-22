import ImpDichotomy.Complexity.MachineHomogeneousDeclarations
import ImpDichotomy.Complexity.MachineHomogeneousTables

/-! # Actual reserved-slot arithmetic and domain-constraint declarations -/

namespace ImpDichotomy.Complexity.HomogeneousMetadataMachine

open Turing Computability MachineComposition Reduction.Homogeneous

abbrev Data := ℕ × ℕ × ℕ × ℕ
abbrev encoding := HomogeneousScalingMachine.namesEncoding
abbrev inputEncoding := UnboundedParserMachine.inputEncoding

def metadata (raw : BinaryInput.Unbounded.InputData) : Data :=
  let n:=raw.1.length
  let L:=raw.2.2.length
  (n+2,(n+2+L,(n+2+L+1+2*L,(HomogeneousDeclarationMachine.capacityUnits raw.2.2).length)))

noncomputable def computableInPolyTime : TM2ComputableInPolyTime inputEncoding encoding metadata := by
  have hd:=productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have ht:=MachineComposition.comp
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have hn:=MachineComposition.comp hd (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hL:=MachineComposition.comp ht (ListLengthMachine.computableInPolyTime UnboundedParserMachine.termEncoding)
  have hc:=MachineComposition.comp (MachineComposition.comp ht HomogeneousDeclarationMachine.capacityUnitsComputableInPolyTime)
    (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have htwo:=constantEncodedComputableInPolyTime inputEncoding finEncodingNatBool 2
  have hone:=constantEncodedComputableInPolyTime inputEncoding finEncodingNatBool 1
  have hm:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn htwo) NatDivisionMachine.addComputableInPolyTime
  have hg:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hL) NatDivisionMachine.addComputableInPolyTime
  have hg1:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hone) NatDivisionMachine.addComputableInPolyTime
  have h2L:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hL) NatDivisionMachine.mulComputableInPolyTime
  have ha:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg1 h2L) NatDivisionMachine.addComputableInPolyTime
  have h:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hm
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hc))
  simpa only [Function.comp_def,metadata] using h

theorem declaration_count (raw : BinaryInput.Unbounded.InputData) :
    (HomogeneousDeclarationMachine.declarations raw).length=(metadata raw).2.2.1+
      (1+2*raw.2.2.length)*(metadata raw).2.2.2 := by
  rw [HomogeneousDeclarationMachine.declarations_length]
  simp only [metadata]
  omega

variable {D : Type} [Fintype D]

def domainEntryEncoding := ProductMachine.encoding PrefixParserMachine.unitEncoding
  (ProductMachine.encoding finEncodingNatBool PrefixParserMachine.unitEncoding)

noncomputable def domainEntry (Γ : Language D) (d : ℕ) (data : Unit × (ℕ × Unit)) : BinaryInput.Unbounded.ConstraintData :=
  (HomogeneousTableMachine.tag Γ d (.inl (.inl ())),[1,data.2.1+2])

noncomputable def domainEntryComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime domainEntryEncoding UnboundedParserMachine.constraintEncoding (domainEntry Γ d) := by
  have hr:=productSecondTotalComputableInPolyTime PrefixParserMachine.unitEncoding
    (ProductMachine.encoding finEncodingNatBool PrefixParserMachine.unitEncoding)
  have hi:=MachineComposition.comp hr (productFirstTotalComputableInPolyTime finEncodingNatBool PrefixParserMachine.unitEncoding)
  have htwo:=constantEncodedComputableInPolyTime domainEntryEncoding finEncodingNatBool 2
  have hx:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi htwo) NatDivisionMachine.addComputableInPolyTime
  have hl:=MachineComposition.comp hx (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have hscope:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime domainEntryEncoding UnboundedParserMachine.natListEncoding [1]) hl)
    (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
  have h:=fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime domainEntryEncoding finEncodingNatBool (HomogeneousTableMachine.tag Γ d (.inl (.inl ())))) hscope
  simpa only [Function.comp_def,domainEntry,List.singleton_append] using h

noncomputable def domains (Γ : Language D) (d : ℕ) (decls : List Unit) : List BinaryInput.Unbounded.ConstraintData :=
  IndexedContextMapMachine.mapFrom (domainEntry Γ d) () 0 decls

noncomputable def domainsComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.declarationEncoding UnboundedParserMachine.constraintListEncoding (domains Γ d) := by
  have ha:=fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime UnboundedParserMachine.declarationEncoding)
    (constantEncodedComputableInPolyTime UnboundedParserMachine.declarationEncoding PrefixParserMachine.unitEncoding ())
  have h:=MachineComposition.comp ha (IndexedContextMapMachine.computableInPolyTime PrefixParserMachine.unitEncoding
    UnboundedParserMachine.constraintEncoding PrefixParserMachine.unitEncoding (domainEntry Γ d) (domainEntryComputableInPolyTime Γ d))
  simpa only [Function.comp_def,domains] using h

theorem domains_length (Γ : Language D) (d : ℕ) (decls : List Unit) : (domains Γ d decls).length=decls.length := by
  have hm:=RationalRowMachine.mapFrom_ofFn (domainEntry Γ d) () 0 decls.length decls.get
  rw [List.ofFn_get] at hm
  rw [domains,hm,List.length_ofFn]

end ImpDichotomy.Complexity.HomogeneousMetadataMachine
