import ImpDichotomy.Complexity.MachineUnboundedParser
import ImpDichotomy.Complexity.MachineHomogeneousScaling
import ImpDichotomy.Complexity.MachineListFlatten

/-! # Explicit polynomial-size declarations and disjoint scaling blocks

Auxiliary capacity is produced by scanning coefficient encoding letters.
No unary array is allocated by iterating a binary numerical value. The
same explicit capacity list is copied once per explicit circuit gate.
-/

namespace ImpDichotomy.Complexity.HomogeneousDeclarationMachine

open Turing Computability MachineComposition Reduction.Homogeneous.AdditionChains

abbrev unitEncoding := PrefixParserMachine.unitEncoding
abbrev unitsEncoding := UnboundedParserMachine.declarationEncoding
abbrev termsEncoding := UnboundedParserMachine.termListEncoding
abbrev inputEncoding := UnboundedParserMachine.inputEncoding

def coefficientUnits (c : RationalCoefficient) : List Unit :=
  let letters:=(RawFractionMachine.encoding.encode c).map (fun _ => ())
  letters++letters

noncomputable def coefficientUnitsComputableInPolyTime : TM2ComputableInPolyTime RawFractionMachine.encoding unitsEncoding coefficientUnits := by
  letI:=RawFractionMachine.encoding.ΓFin
  have hw:=MachineComposition.comp (encodingWordComputableInPolyTime RawFractionMachine.encoding)
    (CertificateListMachine.computableInPolyTime (D := RawFractionMachine.encoding.Γ))
  have hm:=encodedListMapComputableInPolyTime (singletonEncoding RawFractionMachine.encoding.Γ) unitEncoding
    (fun _ => ()) (constantEncodedComputableInPolyTime (singletonEncoding RawFractionMachine.encoding.Γ) unitEncoding ())
  have hu:=MachineComposition.comp hw hm
  have h:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hu hu)
    (FoldMachine.appendComputableInPolyTime unitEncoding)
  simpa only [Function.comp_def,coefficientUnits,id_eq] using h

def capacityUnits (terms : List BinaryInput.Unbounded.TermData) : List Unit :=
  [(),(),()]++terms.flatMap (fun t => coefficientUnits t.1)

noncomputable def capacityUnitsComputableInPolyTime : TM2ComputableInPolyTime termsEncoding unitsEncoding capacityUnits := by
  have hc:=MachineComposition.comp
    (productFirstTotalComputableInPolyTime RawFractionMachine.encoding UnboundedParserMachine.natListEncoding)
    coefficientUnitsComputableInPolyTime
  have hm:=encodedListMapComputableInPolyTime UnboundedParserMachine.termEncoding unitsEncoding (fun t => coefficientUnits t.1) hc
  have hf:=MachineComposition.comp hm (ListFlattenMachine.computableInPolyTime unitEncoding)
  have h:=MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (constantEncodedComputableInPolyTime termsEncoding unitsEncoding [(),(),()]) hf)
    (FoldMachine.appendComputableInPolyTime unitEncoding)
  simpa only [Function.comp_def,capacityUnits,List.flatMap_def] using h

def termUnits (terms : List BinaryInput.Unbounded.TermData) : List Unit := terms.map (fun _ => ())

noncomputable def termUnitsComputableInPolyTime : TM2ComputableInPolyTime termsEncoding unitsEncoding termUnits :=
  encodedListMapComputableInPolyTime UnboundedParserMachine.termEncoding unitEncoding (fun _ => ())
    (constantEncodedComputableInPolyTime UnboundedParserMachine.termEncoding unitEncoding ())

def pool (terms : List BinaryInput.Unbounded.TermData) : List Unit :=
  ((()::termUnits terms)++termUnits terms).flatMap (fun _ => capacityUnits terms)

noncomputable def poolComputableInPolyTime : TM2ComputableInPolyTime termsEncoding unitsEncoding pool := by
  have hb:=MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (constantEncodedComputableInPolyTime termsEncoding unitsEncoding [()]) termUnitsComputableInPolyTime)
    (FoldMachine.appendComputableInPolyTime unitEncoding)
  have hblocks:=MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hb termUnitsComputableInPolyTime)
    (FoldMachine.appendComputableInPolyTime unitEncoding)
  have hcopy:=productSecondTotalComputableInPolyTime unitEncoding unitsEncoding
  have hm:=MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hblocks capacityUnitsComputableInPolyTime)
    (encodedListMapWithContextComputableInPolyTime unitEncoding unitsEncoding unitsEncoding
      (fun data : Unit × List Unit => data.2) hcopy)
  simpa only [Function.comp_def,pool,List.flatMap_def,List.singleton_append] using
    MachineComposition.comp hm (ListFlattenMachine.computableInPolyTime unitEncoding)

def declarations (raw : BinaryInput.Unbounded.InputData) : List Unit :=
  [(),()]++raw.1++termUnits raw.2.2++[()]++termUnits raw.2.2++termUnits raw.2.2++pool raw.2.2

private noncomputable def appendPrograms {A : Type} (ea : FinEncoding A) (blank : ea.Γ)
    {f g : A → List Unit} (hf : TM2ComputableInPolyTime ea unitsEncoding f)
    (hg : TM2ComputableInPolyTime ea unitsEncoding g) :
    TM2ComputableInPolyTime ea unitsEncoding (fun a => f a++g a) :=
  MachineComposition.comp (fanoutComputableInPolyTime blank hf hg) (FoldMachine.appendComputableInPolyTime unitEncoding)

noncomputable def computableInPolyTime : TM2ComputableInPolyTime inputEncoding unitsEncoding declarations := by
  have hd:=productFirstTotalComputableInPolyTime unitsEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding termsEncoding)
  have ht:=MachineComposition.comp
    (productSecondTotalComputableInPolyTime unitsEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding termsEncoding))
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.constraintListEncoding termsEncoding)
  have hu:=MachineComposition.comp ht termUnitsComputableInPolyTime
  have hp:=MachineComposition.comp ht poolComputableInPolyTime
  have h2:=constantEncodedComputableInPolyTime inputEncoding unitsEncoding [(),()]
  have h1:=constantEncodedComputableInPolyTime inputEncoding unitsEncoding [()]
  exact appendPrograms inputEncoding .separator
    (appendPrograms inputEncoding .separator
      (appendPrograms inputEncoding .separator
        (appendPrograms inputEncoding .separator
          (appendPrograms inputEncoding .separator (appendPrograms inputEncoding .separator h2 hd) hu) h1) hu) hu) hp

theorem coefficientUnits_length (c : RationalCoefficient) : (coefficientUnits c).length=2*(RawFractionMachine.encoding.encode c).length := by
  simp [coefficientUnits]
  omega

theorem capacity_length (terms : List BinaryInput.Unbounded.TermData) :
    (capacityUnits terms).length=3+(terms.map (fun t => 2*(RawFractionMachine.encoding.encode t.1).length)).sum := by
  simp [capacityUnits,List.length_flatMap,coefficientUnits_length]
  omega

theorem capacity_covers (terms : List BinaryInput.Unbounded.TermData) (t : BinaryInput.Unbounded.TermData) (ht : t∈terms) :
    auxiliaryCount t.1.numerator t.1.denominator<(capacityUnits terms).length := by
  have hs:=List.le_sum_of_mem (List.mem_map.mpr ⟨t,ht,rfl⟩ : 2*(RawFractionMachine.encoding.encode t.1).length∈terms.map (fun t => 2*(RawFractionMachine.encoding.encode t.1).length))
  rw [capacity_length,auxiliaryCount_eq_size]
  have hc : (RawFractionMachine.encoding.encode t.1).length=t.1.numerator.natAbs.size+t.1.denominator.size+2:=RawFractionMachine.encode_length _
  omega

theorem pool_length (terms : List BinaryInput.Unbounded.TermData) :
    (pool terms).length=(1+2*terms.length)*(capacityUnits terms).length := by
  simp [pool,termUnits,List.length_flatMap,List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.mul_comm]
  ring

theorem declarations_length (raw : BinaryInput.Unbounded.InputData) :
    (declarations raw).length=2+raw.1.length+raw.2.2.length+1+2*raw.2.2.length+
      (1+2*raw.2.2.length)*(capacityUnits raw.2.2).length := by
  simp only [declarations,List.length_append,List.length_cons,List.length_nil,termUnits,List.length_map,pool_length]
  omega

end ImpDichotomy.Complexity.HomogeneousDeclarationMachine
