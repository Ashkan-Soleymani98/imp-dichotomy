import ImpDichotomy.Complexity.QuotientPointDictionary

/-! # Actual reconstruction of named literal quotient class assignments

Every variable-sized item stays on stacks. The only family unfolded into
control is the fixed prime palette times the fixed maximum local dimension.
The final inverse dictionary consists of fixed kernel-class words.
-/

namespace ImpDichotomy.Complexity.QuotientAssignmentMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev inputEncoding := QuotientPointValueMachine.inputEncoding (D := D)
def namedEncoding := ProductMachine.encoding finEncodingNatBool (singletonEncoding (Finset D))
def assignmentEncoding := FoldMachine.listEncoding (namedEncoding (D := D))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool (assignmentEncoding (D := D))

noncomputable def sample (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (i : QuotientPointDictionary.Index w hm) (input : ℕ × ScopedInstanceMachine.Data (D := D)) : ℕ := by
  letI : Fact i.1.val.Prime := ⟨primePalette_primes w hm i.1.property⟩
  exact QuotientPointValueMachine.value w hm R i.1.val (input.1*blockWidth w hm+i.2.val,input.2)

noncomputable def sampleComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (i : QuotientPointDictionary.Index w hm) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool (sample w hm R i) := by
  letI : Fact i.1.val.Prime := ⟨primePalette_primes w hm i.1.property⟩
  have hx:=productFirstTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
  have hr:=productSecondTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
  have hw:=constantEncodedComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool (blockWidth w hm)
  have hmul:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hw)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime)
  have hj:=constantEncodedComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool i.2.val
  have hcol:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmul hj)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcol hr)
    (QuotientPointValueMachine.valueComputableInPolyTime w hm R i.1.val)

noncomputable def samples (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : ℕ × ScopedInstanceMachine.Data (D := D)) : List ℕ :=
  (QuotientPointDictionary.indices w hm).map (fun i => sample w hm R i input)

noncomputable def samplesComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) UnboundedParserMachine.natListEncoding (samples w hm R) := by
  let fs:=(QuotientPointDictionary.indices w hm).map (sample w hm R)
  have hfs : ∀ f∈fs,Nonempty (TM2ComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool f) := by
    intro f hf
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hf
    exact ⟨sampleComputableInPolyTime w hm R i⟩
  have h:=EncodedFiniteFamilyMachine.computableInPolyTime (inputEncoding (D := D)) finEncodingNatBool .separator fs
    (fun f hf => Classical.choice (hfs f hf))
  convert h using 1
  funext input
  simp only [fs,EncodedFiniteFamilyMachine.run,List.map_map,Function.comp_def,samples]

noncomputable def classAt (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : ℕ × ScopedInstanceMachine.Data (D := D)) : Finset D :=
  QuotientPointDictionary.decode w hm (DomainTableMachine.lookup (input.1,input.2.2.1),samples w hm R input)

noncomputable def classAtComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) (singletonEncoding (Finset D)) (classAt w hm R) := by
  have hx:=productFirstTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
  have hr:=productSecondTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
  have hb:=MachineComposition.comp hr
    (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
      (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd:=MachineComposition.comp hb
    (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hs:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd) DomainTableMachine.lookupComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs (samplesComputableInPolyTime w hm R))
    (QuotientPointDictionary.computableInPolyTime w hm)

noncomputable def entry (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : ℕ × ScopedInstanceMachine.Data (D := D)) : ℕ × Finset D := (input.1,classAt w hm R input)

noncomputable def entryComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) (namedEncoding (D := D)) (entry w hm R) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D)))
    (classAtComputableInPolyTime w hm R)

noncomputable def assignment (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : List (ℕ × Finset D) := raw.1.map (fun x => entry w hm R (x,raw))

noncomputable def assignmentComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (assignmentEncoding (D := D)) (assignment w hm R) := by
  have hv:=productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hr:=idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hr)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (namedEncoding (D := D))
      (ScopedInstanceMachine.encoding (D := D)) (entry w hm R) (entryComputableInPolyTime w hm R))

noncomputable def run (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : Bool × List (ℕ × Finset D) :=
  ((ActiveMixedLinearOutputMachine.run w hm R raw).1,assignment w hm R raw)

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) (run w hm R) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (MachineComposition.comp (ActiveMixedLinearOutputMachine.computableInPolyTime w hm R)
      (productFirstTotalComputableInPolyTime finEncodingBoolBool MixedPrimeAffineOutputMachine.blocksEncoding))
    (assignmentComputableInPolyTime w hm R)

theorem assignment_names (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : (assignment w hm R raw).map Prod.fst=raw.1 := by
  simp only [assignment,List.map_map,entry,Function.comp_def]
  exact List.map_id' _

theorem assignment_length (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : (assignment w hm R raw).length=raw.1.length := by
  simp only [assignment,List.length_map]

end ImpDichotomy.Complexity.QuotientAssignmentMachine
