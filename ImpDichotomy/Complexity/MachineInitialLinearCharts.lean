import ImpDichotomy.Complexity.MaintainedLinearQueryCoverage
import ImpDichotomy.Complexity.LinearCheckAllTuplesCorrectness

/-! # Actual Gaussian-output adapter to the maintained mixed-prime chart format -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

def fromBlock (block : MixedPrimeAffineOutputMachine.Block) : Entry :=
  (block.1,(block.2.1.2,block.2.2.map Prod.snd))

noncomputable def fromBlockComputableInPolyTime :
    TM2ComputableInPolyTime PrimeAffineOutputMachine.taggedEncoding entryEncoding fromBlock := by
  let ep := ProductMachine.encoding finEncodingBoolBool UnboundedParserMachine.natListEncoding
  let er := ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding
  let ers := FoldMachine.listEncoding er
  have hprime := productFirstTotalComputableInPolyTime finEncodingNatBool PrimeAffineOutputMachine.naturalOutputEncoding
  have ho := productSecondTotalComputableInPolyTime finEncodingNatBool PrimeAffineOutputMachine.naturalOutputEncoding
  have hp := MachineComposition.comp ho (productFirstTotalComputableInPolyTime ep ers)
  have hpoint := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool UnboundedParserMachine.natListEncoding)
  have hrows := MachineComposition.comp ho (productSecondTotalComputableInPolyTime ep ers)
  have hwords := MachineComposition.comp hrows (encodedListMapComputableInPolyTime er UnboundedParserMachine.natListEncoding Prod.snd
    (productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hprime
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hpoint hwords)

def fromBlocks (blocks : List MixedPrimeAffineOutputMachine.Block) : Data := blocks.map fromBlock

noncomputable def fromBlocksComputableInPolyTime :
    TM2ComputableInPolyTime MixedPrimeAffineOutputMachine.blocksEncoding encoding fromBlocks :=
  encodedListMapComputableInPolyTime PrimeAffineOutputMachine.taggedEncoding entryEncoding fromBlock fromBlockComputableInPolyTime

noncomputable def initialCharts (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : Data := fromBlocks (ActiveMixedLinearOutputMachine.blocks w hm R raw)

noncomputable def initialChartsComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) encoding (initialCharts w hm R) :=
  MachineComposition.comp (ActiveMixedLinearOutputMachine.blocksComputableInPolyTime w hm R) fromBlocksComputableInPolyTime

theorem block_prime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) :
    (ActiveMixedLinearOutputMachine.block w hm R q raw).1=q.val := rfl

theorem initialCharts_eq (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    initialCharts w hm R raw=(primePalette w hm).attach.toList.map
      (fun q=>(q.val,((ActiveMixedLinearOutputMachine.block w hm R q raw).2.1.2,
        (ActiveMixedLinearOutputMachine.block w hm R q raw).2.2.map Prod.snd))) := by
  simp only [initialCharts,fromBlocks,ActiveMixedLinearOutputMachine.blocks,ActiveMixedLinearOutputMachine.blockFunctions,
    EncodedFiniteFamilyMachine.run,List.map_map,Function.comp_def,fromBlock,block_prime]

theorem lookup_initialCharts (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) :
    lookup (initialCharts w hm R raw,q.val)=
      ((ActiveMixedLinearOutputMachine.block w hm R q raw).2.1.2,
        (ActiveMixedLinearOutputMachine.block w hm R q raw).2.2.map Prod.snd) := by
  rw [initialCharts_eq]
  apply lookup_of_mem _ (q.val,((ActiveMixedLinearOutputMachine.block w hm R q raw).2.1.2,
    (ActiveMixedLinearOutputMachine.block w hm R q raw).2.2.map Prod.snd))
  · exact List.mem_map.mpr ⟨q,Finset.mem_toList.mpr (Finset.mem_attach _ _),rfl⟩
  · intro a ha heq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have h : r=q := Subtype.ext heq
    subst r
    rfl

theorem probes_initialCharts (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    probes w hm (initialCharts w hm R raw)=LinearAffineProbeMachine.probes w hm R raw := by
  rw [probes_eq,LinearAffineProbeMachine.probes_eq]
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q hq
  simp only [blockProbes,lookup_initialCharts,List.map_map,LinearAffineProbeMachine.blockProbes,Function.comp_def]
  rfl

theorem pointValue_initialCharts (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) (col : ℕ) :
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    pointValue w hm q.val (col,(initialCharts w hm R raw,raw))=QuotientPointValueMachine.value w hm R q.val (col,raw) := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  rw [pointValue,lookup_initialCharts]
  rfl

theorem value_initialCharts (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) (t : LinearAffineProbeMachine.Probe) (col : ℕ) :
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    value w hm q.val (col,(t,(initialCharts w hm R raw,raw)))=LinearAffineProbeMachine.value w hm R q.val (col,(t,raw)) := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  rw [value,pointValue_initialCharts]
  rfl

theorem assignment_initialCharts (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (t : LinearAffineProbeMachine.Probe) :
    assignment w hm (t,(initialCharts w hm R raw,raw))=LinearProbeAssignmentMachine.assignment w hm R (t,raw) := by
  have hsamples (x : ℕ) : samples w hm (x,(t,(initialCharts w hm R raw,raw)))=
      LinearProbeAssignmentMachine.samples w hm R (x,(t,raw)) := by
    apply List.map_congr_left
    intro i hi
    exact value_initialCharts w hm R raw i.1 t (x*blockWidth w hm+i.2.val)
  have hclass (x : ℕ) : classAt w hm (x,(t,(initialCharts w hm R raw,raw)))=
      LinearProbeAssignmentMachine.classAt w hm R (x,(t,raw)) := by
    rw [classAt,LinearProbeAssignmentMachine.classAt,hsamples]
  apply List.map_congr_left
  intro x hx
  exact Prod.ext rfl (hclass x)

theorem full_initialCharts (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (solve : ScopedInstanceMachine.Data (D := D)→Bool) :
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (initialCharts w hm R raw,raw),raw)=
      LinearProbeAssignmentMachine.checkAll w hm R solve raw := by
  simp only [CrucialFibreCoverageMachine.full,namedProbes,probes_initialCharts,List.all_map,Function.comp_def,
    assignment_initialCharts,CrucialFibreCoverageMachine.test,LinearProbeAssignmentMachine.checkAll,
    LinearProbeAssignmentMachine.answers,LinearProbeAssignmentMachine.test,LinearProbeAssignmentMachine.fibre,List.all_map,id_eq]

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
