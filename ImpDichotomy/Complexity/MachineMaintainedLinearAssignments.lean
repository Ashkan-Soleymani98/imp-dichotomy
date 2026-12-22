import ImpDichotomy.Complexity.MachineMaintainedLinearValues
import ImpDichotomy.Complexity.MachineMaximalCrucialQuery

/-!
# Actual maintained-chart probes as named quotient-class assignments

All coordinates are read from supplied chart words. The fixed finite linear
kernel inverse dictionary converts those coordinates into actual class
Finsets, retaining each declared name. The resulting named anchor/basis
probe list directly supplies the fixed-reference maximal-query program.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

noncomputable def sample (w : (Fin m→D)→D) (hm : 2 ≤ m) (i : QuotientPointDictionary.Index w hm)
    (input : ℕ×Context (D := D)) : ℕ := by
  letI : Fact i.1.val.Prime := ⟨primePalette_primes w hm i.1.property⟩
  exact value w hm i.1.val (input.1*blockWidth w hm+i.2.val,input.2)

noncomputable def sampleComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (i : QuotientPointDictionary.Index w hm) :
    TM2ComputableInPolyTime (valueInputEncoding (D := D)) finEncodingNatBool (sample w hm i) := by
  letI : Fact i.1.val.Prime := ⟨primePalette_primes w hm i.1.property⟩
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hw := constantEncodedComputableInPolyTime (valueInputEncoding (D := D)) finEncodingNatBool (blockWidth w hm)
  have hmul := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hw)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime)
  have hj := constantEncodedComputableInPolyTime (valueInputEncoding (D := D)) finEncodingNatBool i.2.val
  have hcol := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmul hj)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcol hc)
    (valueComputableInPolyTime w hm i.1.val)

noncomputable def samples (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : ℕ×Context (D := D)) : List ℕ :=
  (QuotientPointDictionary.indices w hm).map (fun i=>sample w hm i input)

noncomputable def samplesComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (valueInputEncoding (D := D)) UnboundedParserMachine.natListEncoding (samples w hm) := by
  let fs := (QuotientPointDictionary.indices w hm).map (sample w hm)
  have hfs : ∀f∈fs,Nonempty (TM2ComputableInPolyTime (valueInputEncoding (D := D)) finEncodingNatBool f) := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    exact ⟨sampleComputableInPolyTime w hm i⟩
  have h := EncodedFiniteFamilyMachine.computableInPolyTime (valueInputEncoding (D := D)) finEncodingNatBool
    .separator fs (fun f hf=>Classical.choice (hfs f hf))
  convert h using 1
  funext input
  simp only [fs,EncodedFiniteFamilyMachine.run,List.map_map,Function.comp_def,samples]

noncomputable def classAt (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : ℕ×Context (D := D)) : Finset D :=
  QuotientPointDictionary.decode w hm
    (DomainTableMachine.lookup (input.1,input.2.2.2.2.1),samples w hm input)

noncomputable def classAtComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (valueInputEncoding (D := D)) (singletonEncoding (Finset D)) (classAt w hm) := by
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have href := MachineComposition.comp hc (productSecondTotalComputableInPolyTime LinearAffineProbeMachine.probeEncoding
    (referenceEncoding (D := D)))
  have hraw := MachineComposition.comp href (productSecondTotalComputableInPolyTime encoding (ScopedInstanceMachine.encoding (D := D)))
  have ht := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D))
    (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hdomain := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd)
    DomainTableMachine.lookupComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdomain (samplesComputableInPolyTime w hm))
    (QuotientPointDictionary.computableInPolyTime w hm)

noncomputable def entry (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : ℕ×Context (D := D)) : ℕ×Finset D :=
  (input.1,classAt w hm input)

noncomputable def entryComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (valueInputEncoding (D := D)) (QuotientAssignmentMachine.namedEncoding (D := D)) (entry w hm) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))) (classAtComputableInPolyTime w hm)

noncomputable def assignment (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Context (D := D)) : LinearFibreMachine.Named (D := D) :=
  input.2.2.1.map (fun x=>entry w hm (x,input))

noncomputable def assignmentComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) (LinearFibreMachine.namedEncoding (D := D)) (assignment w hm) := by
  have href := productSecondTotalComputableInPolyTime LinearAffineProbeMachine.probeEncoding (referenceEncoding (D := D))
  have hraw := MachineComposition.comp href (productSecondTotalComputableInPolyTime encoding (ScopedInstanceMachine.encoding (D := D)))
  have hnames := MachineComposition.comp hraw (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnames
    (idComputableInPolyTime (contextEncoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (QuotientAssignmentMachine.namedEncoding (D := D))
      (contextEncoding (D := D)) (entry w hm) (entryComputableInPolyTime w hm))

noncomputable def namedProbes (w : (Fin m→D)→D) (hm : 2 ≤ m) (reference : Reference (D := D)) :
    List (CrucialFibreCoverageMachine.Probe (D := D)) :=
  (probes w hm reference.1).map (fun probe=>assignment w hm (probe,reference))

noncomputable def namedProbesComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (referenceEncoding (D := D)) (CrucialFibreCoverageMachine.probesEncoding (D := D)) (namedProbes w hm) := by
  have hcharts := productFirstTotalComputableInPolyTime encoding (ScopedInstanceMachine.encoding (D := D))
  have hp := MachineComposition.comp hcharts (probesComputableInPolyTime w hm)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (idComputableInPolyTime (referenceEncoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime LinearAffineProbeMachine.probeEncoding
      (LinearFibreMachine.namedEncoding (D := D)) (referenceEncoding (D := D))
      (assignment w hm) (assignmentComputableInPolyTime w hm))

noncomputable def prepare (w : (Fin m→D)→D) (hm : 2 ≤ m) (reference : Reference (D := D)) :
    CrucialRoundMachine.Reference (D := D) := (namedProbes w hm reference,reference.2)

noncomputable def prepareComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (referenceEncoding (D := D)) (CrucialRoundMachine.referenceEncoding (D := D)) (prepare w hm) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator (namedProbesComputableInPolyTime w hm)
    (productSecondTotalComputableInPolyTime encoding (ScopedInstanceMachine.encoding (D := D)))

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
