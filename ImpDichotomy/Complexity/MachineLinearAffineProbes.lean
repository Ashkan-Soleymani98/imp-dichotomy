import ImpDichotomy.Complexity.MachineLinearFibreCalls
import ImpDichotomy.Complexity.MachineNatPrimeResidue
import ImpDichotomy.Complexity.MachineListFlatten

/-! # Actual base-point and affine-direction probes

A probe holds a Boolean, a binary prime name and an explicit direction word.
The finite prime palette is program data. The number of probes follows the
actual Gaussian output lists; no binary counter is unfolded by its value.
Coordinates outside the active column list are always zero.
-/

namespace ImpDichotomy.Complexity.LinearAffineProbeMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Probe := Bool × (ℕ × List ℕ)
def probeEncoding : FinEncoding Probe := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding)
def probesEncoding := FoldMachine.listEncoding probeEncoding

def base : Probe := (false,(0,[]))
def direction (p : ℕ) (row : ℕ × List ℕ) : Probe := (true,(p,row.2))

noncomputable def directionComputableInPolyTime (p : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding)
      probeEncoding (direction p) := by
  have hv:=productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
  have hp:=constantEncodedComputableInPolyTime (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding) finEncodingNatBool p
  have hb:=constantEncodedComputableInPolyTime (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding) finEncodingBoolBool true
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hb
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hv)

noncomputable def blockProbes (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (q : primePalette w hm) (raw : ScopedInstanceMachine.Data (D := D)) : List Probe :=
  ((ActiveMixedLinearOutputMachine.block w hm R q raw).2.2).map (direction q.val)

noncomputable def blockProbesComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (q : primePalette w hm) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) probesEncoding (blockProbes w hm R q) := by
  letI : Fact q.val.Prime:=⟨primePalette_primes w hm q.property⟩
  have ho:=MachineComposition.comp (ActiveLinearAffineOutputMachine.computableInPolyTime w hm R q.val)
    (productSecondTotalComputableInPolyTime finEncodingNatBool PrimeAffineOutputMachine.naturalOutputEncoding)
  have hd:=MachineComposition.comp ho (productSecondTotalComputableInPolyTime
    (ProductMachine.encoding finEncodingBoolBool UnboundedParserMachine.natListEncoding)
    (FoldMachine.listEncoding (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding)))
  exact MachineComposition.comp hd (encodedListMapComputableInPolyTime _ probeEncoding
    (direction q.val) (directionComputableInPolyTime q.val))

noncomputable def functions (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :=
  (primePalette w hm).attach.toList.map (blockProbes w hm R)

noncomputable def probes (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : List Probe :=
  base::(EncodedFiniteFamilyMachine.run (functions w hm R) raw).flatten

noncomputable def probesComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) probesEncoding (probes w hm R) := by
  have hfs : ∀ f∈functions w hm R,Nonempty (TM2ComputableInPolyTime
      (ScopedInstanceMachine.encoding (D := D)) probesEncoding f) := by
    intro f hf
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hf
    exact ⟨blockProbesComputableInPolyTime w hm R q⟩
  have hfamilies:=EncodedFiniteFamilyMachine.computableInPolyTime _ probesEncoding ProductMachine.Symbol.separator
    (functions w hm R) (fun f hf => Classical.choice (hfs f hf))
  have hflat:=MachineComposition.comp hfamilies (ListFlattenMachine.computableInPolyTime probeEncoding)
  have hbase:=constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) probesEncoding [base]
  simpa only [Function.comp_def,probes,List.singleton_append] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hbase hflat)
    (FoldMachine.appendComputableInPolyTime probeEncoding)

theorem probes_eq (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    probes w hm R raw=base::((primePalette w hm).attach.toList.flatMap (fun q => blockProbes w hm R q raw)) := by
  simp only [probes,functions,EncodedFiniteFamilyMachine.run,List.map_map,Function.comp_def,List.flatMap_def]

theorem mem_probes_iff (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (t : Probe) :
    t∈probes w hm R raw ↔ t=base ∨ ∃ q : primePalette w hm,
      ∃ row∈(ActiveMixedLinearOutputMachine.block w hm R q raw).2.2,t=direction q.val row := by
  classical
  rw [probes_eq,List.mem_cons]
  simp only [List.mem_flatMap,blockProbes,List.mem_map,Finset.mem_toList,Finset.mem_attach,true_and]
  constructor
  · rintro (h|⟨q,row,hr,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q,row,hr,h.symm⟩
  · rintro (h|⟨q,row,hr,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q,row,hr,h.symm⟩

theorem blockProbes_length (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) :
    (blockProbes w hm R q raw).length≤(ActiveLinearCoordinateMachine.columns w hm q.val raw).length := by
  simpa only [blockProbes,List.length_map] using ActiveMixedLinearOutputMachine.block_direction_count w hm R raw q

def contextEncoding := ProductMachine.encoding probeEncoding (ScopedInstanceMachine.encoding (D := D))
def inputEncoding := ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D))

/-- A stack-held word lookup, total even on malformed probes. -/
noncomputable def displacement (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (input : ℕ × (Probe × ScopedInstanceMachine.Data (D := D))) : ℕ :=
  let found:=ListIndexOfMachine.indexOf (ActiveLinearCoordinateMachine.columns w hm p input.2.2,input.1)
  if found.1 && input.2.1.1 && decide (input.2.1.2.1=p) then (input.2.1.2.2[found.2]?).getD 0 else 0

noncomputable def displacementComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool (displacement w hm p) := by
  let ec:=contextEncoding (D := D)
  have hx:=productFirstTotalComputableInPolyTime finEncodingNatBool ec
  have hc:=productSecondTotalComputableInPolyTime finEncodingNatBool ec
  have ht:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime probeEncoding (ScopedInstanceMachine.encoding (D := D)))
  have hr:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime probeEncoding (ScopedInstanceMachine.encoding (D := D)))
  have hcols:=MachineComposition.comp hr (ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p)
  have hf:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols hx) ListIndexOfMachine.natComputableInPolyTime
  have hb:=MachineComposition.comp hf (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hi:=MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hen:=MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding))
  have hv:=MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding))
  have hp:=MachineComposition.comp hv (productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have hrow:=MachineComposition.comp hv (productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have heq:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (constantEncodedComputableInPolyTime _ finEncodingNatBool p)) natEqualityComputableInPolyTime
  have hfirst:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hen) BooleanListMachine.andComputableInPolyTime
  have hguard:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfirst heq) BooleanListMachine.andComputableInPolyTime
  have hget:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrow hi)
    (MachineComposition.comp (ListIndexMachine.computableInPolyTime finEncodingNatBool) (optionGetDComputableInPolyTime finEncodingNatBool 0))
  exact ConditionalMachine.branchComputableInPolyTime _ finEncodingNatBool ProductMachine.Symbol.separator hguard hget
    (constantEncodedComputableInPolyTime _ finEncodingNatBool 0)

/-- The actual particular coordinate plus an optional active direction. -/
noncomputable def value (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (input : ℕ × (Probe × ScopedInstanceMachine.Data (D := D))) : ℕ :=
  ((QuotientPointValueMachine.value w hm R p (input.1,input.2.2) : ZMod p)+
    (displacement w hm p input : ZMod p)).val

noncomputable def valueComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime] :
    TM2ComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool (value w hm R p) := by
  have hx:=productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hc:=productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hr:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime probeEncoding (ScopedInstanceMachine.encoding (D := D)))
  have hv:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hr)
    (QuotientPointValueMachine.valueComputableInPolyTime w hm R p)
  have ha:=MachineComposition.comp hv (NatPrimeResidueMachine.computableInPolyTime p)
  have hb:=MachineComposition.comp (displacementComputableInPolyTime w hm p) (NatPrimeResidueMachine.computableInPolyTime p)
  have hadd:=FiniteEncodedFunctionMachine.computableInPolyTime
    (ProductMachine.encoding (singletonEncoding (ZMod p)) (singletonEncoding (ZMod p)))
    (singletonEncoding (ZMod p)) (0 : ZMod p) (0 : ZMod p)
    (fun pair : ZMod p × ZMod p => pair.1+pair.2)
  have hval:=finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun x : ZMod p => x.val)
  exact MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb) hadd) hval

theorem displacement_base (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (col : ℕ) : displacement w hm p (col,(base,raw))=0 := by
  simp only [displacement,base,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]

theorem value_base (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) (col : ℕ) :
    value w hm R p (col,(base,raw))=QuotientPointValueMachine.value w hm R p (col,raw) := by
  rw [value,displacement_base,Nat.cast_zero,add_zero,QuotientPointValueMachine.value_canonical]

theorem displacement_absent (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (t : Probe) (col : ℕ)
    (h : col∉ActiveLinearCoordinateMachine.columns w hm p raw) : displacement w hm p (col,(t,raw))=0 := by
  simp only [displacement,ListIndexOfMachine.indexOf_absent _ _ h,Bool.false_and,Bool.false_eq_true,ite_false]

theorem value_absent (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) (t : Probe) (col : ℕ)
    (h : col∉ActiveLinearCoordinateMachine.columns w hm p raw) : value w hm R p (col,(t,raw))=0 := by
  simp only [value,QuotientPointValueMachine.value_absent w hm R p raw col h,
    displacement_absent w hm p raw t col h,Nat.cast_zero,add_zero,ZMod.val_zero]

end ImpDichotomy.Complexity.LinearAffineProbeMachine
