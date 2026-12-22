import ImpDichotomy.Complexity.MachineLinearAffineProbes

/-! # Actual quotient-class assignments and recursive fibre calls for probes

Probe words never enter finite control. A fixed family of coordinate lookups
is followed by the literal quotient-witness inverse dictionary. On represented
closed nonempty domains, every probe gives genuine kernel classes, regardless
of whether those classes jointly solve the quotient constraints.
-/

namespace ImpDichotomy.Complexity.LinearProbeAssignmentMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary
open LinearAffineProbeMachine (Probe probeEncoding)

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev contextEncoding := LinearAffineProbeMachine.contextEncoding (D := D)
abbrev inputEncoding := LinearAffineProbeMachine.inputEncoding (D := D)

noncomputable def sample (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (i : QuotientPointDictionary.Index w hm) (input : ℕ × (Probe × ScopedInstanceMachine.Data (D := D))) : ℕ := by
  letI : Fact i.1.val.Prime:=⟨primePalette_primes w hm i.1.property⟩
  exact LinearAffineProbeMachine.value w hm R i.1.val (input.1*blockWidth w hm+i.2.val,input.2)

noncomputable def sampleComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (i : QuotientPointDictionary.Index w hm) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool (sample w hm R i) := by
  letI : Fact i.1.val.Prime:=⟨primePalette_primes w hm i.1.property⟩
  have hx:=productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hc:=productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hw:=constantEncodedComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool (blockWidth w hm)
  have hmul:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hw)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime)
  have hj:=constantEncodedComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool i.2.val
  have hcol:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmul hj)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcol hc)
    (LinearAffineProbeMachine.valueComputableInPolyTime w hm R i.1.val)

noncomputable def samples (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : ℕ × (Probe × ScopedInstanceMachine.Data (D := D))) : List ℕ :=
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
    (input : ℕ × (Probe × ScopedInstanceMachine.Data (D := D))) : Finset D :=
  QuotientPointDictionary.decode w hm
    (DomainTableMachine.lookup (input.1,input.2.2.2.1),samples w hm R input)

noncomputable def classAtComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) (singletonEncoding (Finset D)) (classAt w hm R) := by
  have hx:=productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hc:=productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hr:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime probeEncoding (ScopedInstanceMachine.encoding (D := D)))
  have hb:=MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd:=MachineComposition.comp hb (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D))
    (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hs:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd) DomainTableMachine.lookupComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs (samplesComputableInPolyTime w hm R))
    (QuotientPointDictionary.computableInPolyTime w hm)

noncomputable def entry (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : ℕ × (Probe × ScopedInstanceMachine.Data (D := D))) : ℕ × Finset D := (input.1,classAt w hm R input)

noncomputable def entryComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) (QuotientAssignmentMachine.namedEncoding (D := D)) (entry w hm R) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D)))
    (classAtComputableInPolyTime w hm R)

noncomputable def assignment (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : Probe × ScopedInstanceMachine.Data (D := D)) : LinearFibreMachine.Named (D := D) :=
  input.2.1.map (fun x => entry w hm R (x,input))

noncomputable def assignmentComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) (LinearFibreMachine.namedEncoding (D := D)) (assignment w hm R) := by
  have hr:=productSecondTotalComputableInPolyTime probeEncoding (ScopedInstanceMachine.encoding (D := D))
  have hv:=MachineComposition.comp hr (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (idComputableInPolyTime (contextEncoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (QuotientAssignmentMachine.namedEncoding (D := D))
      (contextEncoding (D := D)) (entry w hm R) (entryComputableInPolyTime w hm R))

noncomputable def fibre (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : Probe × ScopedInstanceMachine.Data (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  LinearFibreMachine.fibre (input.2,assignment w hm R input)

noncomputable def fibreComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) (fibre w hm R) := by
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productSecondTotalComputableInPolyTime probeEncoding (ScopedInstanceMachine.encoding (D := D)))
    (assignmentComputableInPolyTime w hm R)) LinearFibreMachine.computableInPolyTime

noncomputable def test (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (input : Probe × ScopedInstanceMachine.Data (D := D)) : Bool := solve (fibre w hm R input)

noncomputable def testComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) finEncodingBoolBool (test w hm R solve) :=
  MachineComposition.comp (fibreComputableInPolyTime w hm R) hsolve

noncomputable def answers (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) : List Bool :=
  (LinearAffineProbeMachine.probes w hm R raw).map (fun t => test w hm R solve (t,raw))

noncomputable def answersComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (FoldMachine.listEncoding finEncodingBoolBool) (answers w hm R solve) := by
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (LinearAffineProbeMachine.probesComputableInPolyTime w hm R) (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime probeEncoding finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D))
      (test w hm R solve) (testComputableInPolyTime w hm R solve hsolve))

noncomputable def checkAll (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) : Bool := (answers w hm R solve raw).all id

noncomputable def checkAllComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (checkAll w hm R solve) :=
  MachineComposition.comp (answersComputableInPolyTime w hm R solve hsolve) BooleanListMachine.allComputableInPolyTime

end ImpDichotomy.Complexity.LinearProbeAssignmentMachine
