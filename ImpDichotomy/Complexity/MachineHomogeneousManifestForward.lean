import ImpDichotomy.Complexity.HomogeneousCircuitCodec
import ImpDichotomy.Complexity.MachineContextFilter
import ImpDichotomy.Complexity.MachineListDedup
import ImpDichotomy.Complexity.MachineListIndexOf
import ImpDichotomy.Complexity.MachineNatListEquality
import ImpDichotomy.Complexity.MachineNatDivisionStep

/-!
# An actual shared circuit manifest for every sparse polynomial input

Nonconstant whole factor words are deduplicated, retaining Lean's literal
last-occurrence order. A zero gate starts the accumulator; each source term
emits one scale gate and one addition gate. All positions and lengths are
binary machine data. Coefficients are copied without normalization.
-/

namespace ImpDichotomy.Complexity.HomogeneousManifestForwardMachine

open Turing Computability MachineComposition HomogeneousExpansionMachine

abbrev Word := HomogeneousCircuitInputMachine.Word
abbrev Catalogue := HomogeneousCircuitInputMachine.Catalogue
abbrev RawInput := BinaryInput.Unbounded.InputData
abbrev inputEncoding := UnboundedParserMachine.inputEncoding

def leaves (raw : RawInput) : Catalogue :=
  ((raw.2.2.map Prod.snd).filter (fun word => decide (word≠[]))).dedup

def base (raw : RawInput) : ℕ := 1+(leaves raw).length

def leafReference (pair : Word × Catalogue) : ℕ :=
  if pair.1=[] then 0 else 1+(ListIndexOfMachine.indexOf (pair.2,pair.1)).2

def initialGate : RawGate := (1,(RationalCoefficient.rawZero,(0,0)))

def entry (pair : BinaryInput.Unbounded.TermData × (ℕ × Catalogue)) : List RawGate :=
  [(1,(pair.1.1,(leafReference (pair.1.2,pair.2.2),0))),
   (0,(RationalCoefficient.rawZero,
     (1+pair.2.2.length+2*pair.2.1,1+pair.2.2.length+2*pair.2.1+1)))]

def entries (raw : RawInput) : List (List RawGate) :=
  IndexedContextMapMachine.mapFrom entry (leaves raw) 0 raw.2.2

def gates (raw : RawInput) : List RawGate := initialGate::(entries raw).flatten

def finalReference (raw : RawInput) : ℕ := base raw+2*raw.2.2.length

def write (raw : RawInput) : Data :=
  ((raw.1,raw.2.1),(leaves raw,(gates raw,finalReference raw)))

def binary (raw : RawInput) : Bits := codec.encode (write raw)

theorem leaves_nodup (raw : RawInput) : (leaves raw).Nodup := List.nodup_dedup _

theorem mem_leaves_iff (raw : RawInput) (word : Word) :
    word∈leaves raw ↔ word≠[] ∧ ∃ t∈raw.2.2,t.2=word := by
  simp only [leaves,List.mem_dedup,List.mem_filter,decide_eq_true_eq,List.mem_map]
  tauto

@[simp] theorem entry_length (pair : BinaryInput.Unbounded.TermData × (ℕ × Catalogue)) :
    (entry pair).length=2 := rfl

noncomputable def termsComputableInPolyTime :
    TM2ComputableInPolyTime inputEncoding UnboundedParserMachine.termListEncoding
      (fun raw : RawInput => raw.2.2) :=
  MachineComposition.comp (productSecondTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)

noncomputable def filteredWordsComputableInPolyTime :
    TM2ComputableInPolyTime HomogeneousCircuitInputMachine.catalogueEncoding
      HomogeneousCircuitInputMachine.catalogueEncoding
      (fun words : Catalogue => words.filter (fun word => decide (word≠[]))) := by
  let ew:=HomogeneousCircuitInputMachine.wordEncoding
  let eu:=PrefixParserMachine.unitEncoding
  let ei:=ProductMachine.encoding ew eu
  have hw:=productFirstTotalComputableInPolyTime ew eu
  have hempty:=constantEncodedComputableInPolyTime ei ew ([] : Word)
  have he:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hempty)
    NatListEqualityMachine.computableInPolyTime
  have hn:=MachineComposition.comp he booleanNotComputableInPolyTime
  have htest : TM2ComputableInPolyTime ei finEncodingBoolBool
      (fun pair : Word × Unit => decide (pair.1≠[])) := by
    simpa only [Function.comp_def,decide_not] using hn
  have hf:=ContextFilterMachine.computableInPolyTime ew eu _ htest
  have hp:=fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime HomogeneousCircuitInputMachine.catalogueEncoding)
    (constantEncodedComputableInPolyTime HomogeneousCircuitInputMachine.catalogueEncoding eu ())
  simpa only [Function.comp_def] using MachineComposition.comp hp hf

noncomputable def leavesComputableInPolyTime :
    TM2ComputableInPolyTime inputEncoding HomogeneousCircuitInputMachine.catalogueEncoding leaves := by
  have hw:=productSecondTotalComputableInPolyTime RawFractionMachine.encoding HomogeneousCircuitInputMachine.wordEncoding
  have hm:=encodedListMapComputableInPolyTime UnboundedParserMachine.termEncoding
    HomogeneousCircuitInputMachine.wordEncoding Prod.snd hw
  have hd:=ListDedupMachine.computableInPolyTime HomogeneousCircuitInputMachine.wordEncoding
    NatListEqualityMachine.computableInPolyTime
  simpa only [Function.comp_def,leaves] using MachineComposition.comp
    (MachineComposition.comp (MachineComposition.comp termsComputableInPolyTime hm)
      filteredWordsComputableInPolyTime) hd

def leafReferenceEncoding : FinEncoding (Word × Catalogue) :=
  ProductMachine.encoding HomogeneousCircuitInputMachine.wordEncoding HomogeneousCircuitInputMachine.catalogueEncoding

noncomputable def leafReferenceComputableInPolyTime :
    TM2ComputableInPolyTime leafReferenceEncoding finEncodingNatBool leafReference := by
  have hw:=productFirstTotalComputableInPolyTime HomogeneousCircuitInputMachine.wordEncoding
    HomogeneousCircuitInputMachine.catalogueEncoding
  have hwords:=productSecondTotalComputableInPolyTime HomogeneousCircuitInputMachine.wordEncoding
    HomogeneousCircuitInputMachine.catalogueEncoding
  have hi:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hwords hw)
    (ListIndexOfMachine.computableInPolyTime HomogeneousCircuitInputMachine.wordEncoding NatListEqualityMachine.computableInPolyTime)
  have hn:=MachineComposition.comp hi (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hone:=constantEncodedComputableInPolyTime leafReferenceEncoding finEncodingNatBool 1
  have hnonconstant:=MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hone hn) NatDivisionMachine.addComputableInPolyTime
  have hempty:=constantEncodedComputableInPolyTime leafReferenceEncoding HomogeneousCircuitInputMachine.wordEncoding ([] : Word)
  have he:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hempty)
    NatListEqualityMachine.computableInPolyTime
  have hz:=constantEncodedComputableInPolyTime leafReferenceEncoding finEncodingNatBool 0
  simpa only [Function.comp_def,leafReference,Bool.decide_iff] using
    ConditionalMachine.branchComputableInPolyTime leafReferenceEncoding finEncodingNatBool
      ProductMachine.Symbol.separator he hz hnonconstant

def entryEncoding : FinEncoding (BinaryInput.Unbounded.TermData × (ℕ × Catalogue)) :=
  ProductMachine.encoding UnboundedParserMachine.termEncoding
    (ProductMachine.encoding finEncodingNatBool HomogeneousCircuitInputMachine.catalogueEncoding)

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime entryEncoding rawGatesEncoding entry := by
  let ec:=ProductMachine.encoding finEncodingNatBool HomogeneousCircuitInputMachine.catalogueEncoding
  have ht:=productFirstTotalComputableInPolyTime UnboundedParserMachine.termEncoding ec
  have hp:=productSecondTotalComputableInPolyTime UnboundedParserMachine.termEncoding ec
  have hc:=MachineComposition.comp ht (productFirstTotalComputableInPolyTime RawFractionMachine.encoding HomogeneousCircuitInputMachine.wordEncoding)
  have hw:=MachineComposition.comp ht (productSecondTotalComputableInPolyTime RawFractionMachine.encoding HomogeneousCircuitInputMachine.wordEncoding)
  have hi:=MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool HomogeneousCircuitInputMachine.catalogueEncoding)
  have hwords:=MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool HomogeneousCircuitInputMachine.catalogueEncoding)
  have hlen:=MachineComposition.comp hwords (ListLengthMachine.computableInPolyTime HomogeneousCircuitInputMachine.wordEncoding)
  have hleaf:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hwords)
    leafReferenceComputableInPolyTime
  have hzero:=constantEncodedComputableInPolyTime entryEncoding finEncodingNatBool 0
  have hone:=constantEncodedComputableInPolyTime entryEncoding finEncodingNatBool 1
  have htwo:=constantEncodedComputableInPolyTime entryEncoding finEncodingNatBool 2
  have hrawZero:=constantEncodedComputableInPolyTime entryEncoding RawFractionMachine.encoding RationalCoefficient.rawZero
  have hbase:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hone hlen)
    NatDivisionMachine.addComputableInPolyTime
  have hdouble:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hi)
    NatDivisionMachine.mulComputableInPolyTime
  have hprevious:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hbase hdouble)
    NatDivisionMachine.addComputableInPolyTime
  have hscaled:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hprevious hone)
    NatDivisionMachine.addComputableInPolyTime
  have hscale:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hone
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hleaf hzero))
  have hadd:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hzero
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrawZero
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hprevious hscaled))
  have hfirst:=MachineComposition.comp hscale (FoldMachine.singletonComputableInPolyTime rawGateEncoding)
  have hlast:=MachineComposition.comp hadd (FoldMachine.singletonComputableInPolyTime rawGateEncoding)
  simpa only [Function.comp_def,entry,List.singleton_append] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfirst hlast)
    (FoldMachine.appendComputableInPolyTime rawGateEncoding)

noncomputable def entriesComputableInPolyTime :
    TM2ComputableInPolyTime inputEncoding (FoldMachine.listEncoding rawGatesEncoding) entries := by
  have hm:=IndexedContextMapMachine.computableInPolyTime UnboundedParserMachine.termEncoding
    rawGatesEncoding HomogeneousCircuitInputMachine.catalogueEncoding entry entryComputableInPolyTime
  simpa only [Function.comp_def,entries] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator termsComputableInPolyTime leavesComputableInPolyTime) hm

noncomputable def gatesComputableInPolyTime :
    TM2ComputableInPolyTime inputEncoding rawGatesEncoding gates := by
  have ht:=MachineComposition.comp entriesComputableInPolyTime (ListFlattenMachine.computableInPolyTime rawGateEncoding)
  have hh:=constantEncodedComputableInPolyTime inputEncoding rawGatesEncoding [initialGate]
  simpa only [Function.comp_def,gates,List.singleton_append] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hh ht) (FoldMachine.appendComputableInPolyTime rawGateEncoding)

noncomputable def finalReferenceComputableInPolyTime :
    TM2ComputableInPolyTime inputEncoding finEncodingNatBool finalReference := by
  have hl:=MachineComposition.comp leavesComputableInPolyTime
    (ListLengthMachine.computableInPolyTime HomogeneousCircuitInputMachine.wordEncoding)
  have hn:=MachineComposition.comp termsComputableInPolyTime
    (ListLengthMachine.computableInPolyTime UnboundedParserMachine.termEncoding)
  have hone:=constantEncodedComputableInPolyTime inputEncoding finEncodingNatBool 1
  have htwo:=constantEncodedComputableInPolyTime inputEncoding finEncodingNatBool 2
  have hb:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hone hl)
    NatDivisionMachine.addComputableInPolyTime
  have ht:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hn)
    NatDivisionMachine.mulComputableInPolyTime
  simpa only [Function.comp_def,finalReference,base] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb ht) NatDivisionMachine.addComputableInPolyTime

noncomputable def computableInPolyTime : TM2ComputableInPolyTime inputEncoding encoding write := by
  have hd:=productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have hb:=productSecondTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have hc:=MachineComposition.comp hb (productFirstTotalComputableInPolyTime
    UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  simpa only [Function.comp_def,write] using fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hc)
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator leavesComputableInPolyTime
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator gatesComputableInPolyTime finalReferenceComputableInPolyTime))

noncomputable def binaryComputableInPolyTime : TM2ComputableInPolyTime inputEncoding bitsEncoding binary := by
  simpa only [Function.comp_def,binary] using MachineComposition.comp computableInPolyTime
    HomogeneousExpansionMachine.encodeComputableInPolyTime

@[simp] theorem decode_binary (raw : RawInput) : codec.decode (binary raw)=some (write raw) :=
  codec.decode_encode _

end ImpDichotomy.Complexity.HomogeneousManifestForwardMachine
