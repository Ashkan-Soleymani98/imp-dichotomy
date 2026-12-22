import ImpDichotomy.Complexity.MachinePrefixForkReadback

/-! # Actual bounded enumeration and collection of all prefix-fork witnesses -/

namespace ImpDichotomy.Complexity.PrefixForkSampleMachine

open Turing Computability MachineComposition Algorithm Algebra

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

abbrev Candidate (D : Type) := PrefixForkWitnessMachine.Candidate D
abbrev candidateEncoding := PrefixForkWitnessMachine.candidateEncoding (D := D)
abbrev candidatesEncoding := FoldMachine.listEncoding (candidateEncoding (D := D))
abbrev valuesEncoding := LabeledPolynomialMachine.valuesEncoding (D := D)
abbrev pointsEncoding := FoldMachine.listEncoding (valuesEncoding (D := D))
abbrev pairEncoding := ProductMachine.encoding (singletonEncoding D) (singletonEncoding D)
abbrev readContextEncoding := ProductMachine.encoding UnitVectorMachine.columnsEncoding finEncodingNatBool

def pairs (domain : D≃Fin k) : List (D×D) :=
  (finiteDomainAlphabet domain).flatMap (fun a=>(finiteDomainAlphabet domain).map (fun b=>(a,b)))

theorem pairs_length (domain : D≃Fin k) : (pairs domain).length=k*k := by
  simp [pairs,List.length_flatMap,finiteDomainAlphabet_length]

theorem pairs_complete (domain : D≃Fin k) (a b : D) : (a,b)∈pairs domain :=
  List.mem_flatMap.mpr ⟨a,finiteDomainAlphabet_complete domain a,
    List.mem_map.mpr ⟨b,finiteDomainAlphabet_complete domain b,rfl⟩⟩

def candidatesFor (domain : D≃Fin k) (i : ℕ) : List (Candidate D) := (pairs domain).map (fun ab=>(i,ab))

noncomputable def candidatesForComputableInPolyTime (domain : D≃Fin k) :
    TM2ComputableInPolyTime finEncodingNatBool candidatesEncoding (candidatesFor domain) := by
  have hp := constantEncodedComputableInPolyTime finEncodingNatBool (FoldMachine.listEncoding (pairEncoding (D := D))) (pairs domain)
  have hswap := productSwapComputableInPolyTime (pairEncoding (D := D)) finEncodingNatBool
  have hm := encodedListMapWithContextComputableInPolyTime (pairEncoding (D := D)) candidateEncoding finEncodingNatBool
    (fun pair : (D×D)×ℕ=>(pair.2,pair.1)) hswap
  simpa only [candidatesFor,Function.comp_def] using MachineComposition.comp
    (fanoutComputableInPolyTime false hp (idComputableInPolyTime finEncodingNatBool)) hm

def candidates (domain : D≃Fin k) (declarations : List Unit) : List (Candidate D) :=
  (UnitVectorMachine.indices declarations).flatMap (candidatesFor domain)

noncomputable def candidatesComputableInPolyTime (domain : D≃Fin k) :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding candidatesEncoding (candidates domain) := by
  simpa only [candidates,Function.comp_def] using MachineComposition.comp UnitVectorMachine.indicesComputableInPolyTime
    (ListFlattenMachine.flatMapComputableInPolyTime finEncodingNatBool candidateEncoding
      (candidatesFor domain) (candidatesForComputableInPolyTime domain))

def readWithContext (default : D) (input : List D×(List Unit×ℕ)) : List (List D) :=
  PrefixForkReadbackMachine.readback default (input.2.1,(input.2.2,input.1))

noncomputable def readWithContextComputableInPolyTime (default : D) :
    TM2ComputableInPolyTime (ProductMachine.encoding valuesEncoding readContextEncoding) pointsEncoding
      (readWithContext default) := by
  have hw := productFirstTotalComputableInPolyTime (valuesEncoding (D := D)) readContextEncoding
  have hc := productSecondTotalComputableInPolyTime (valuesEncoding (D := D)) readContextEncoding
  have hd := MachineComposition.comp hc (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding finEncodingNatBool)
  have hi := MachineComposition.comp hc (productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding finEncodingNatBool)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hw))
    (PrefixForkReadbackMachine.computableInPolyTime default)

noncomputable def entry (Γ : Language D) (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (input : Candidate D×BinaryInput.Unbounded.InputData) : List (List D) :=
  (PinnedWitnessMachine.selected Γ domain default decider (PrefixForkWitnessMachine.prepare input)).flatMap
    (fun word=>readWithContext default (word,(input.2.1,input.1.1)))

noncomputable def entryComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (default : D)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (PrefixForkWitnessMachine.encoding (D := D)) pointsEncoding (entry Γ domain default decider) := by
  have hs := MachineComposition.comp (PrefixForkWitnessMachine.prepareComputableInPolyTime (D := D))
    (PinnedWitnessMachine.selectedComputableInPolyTime Γ domain default decider htime)
  have hcandidate := productFirstTotalComputableInPolyTime (candidateEncoding (D := D)) UnboundedParserMachine.inputEncoding
  have hi := MachineComposition.comp hcandidate (productFirstTotalComputableInPolyTime finEncodingNatBool (pairEncoding (D := D)))
  have hraw := productSecondTotalComputableInPolyTime (candidateEncoding (D := D)) UnboundedParserMachine.inputEncoding
  have hd := MachineComposition.comp (MachineComposition.comp hraw
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)))
    TaylorBinaryMachine.declarationAdapter
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hi
  have hm := encodedListMapWithContextComputableInPolyTime valuesEncoding pointsEncoding readContextEncoding
    (readWithContext default) (readWithContextComputableInPolyTime default)
  simpa only [entry,Function.comp_def,List.flatMap_def] using MachineComposition.comp
    (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hctx) hm)
    (ListFlattenMachine.computableInPolyTime valuesEncoding)

noncomputable def sample (Γ : Language D) (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List (List D) :=
  (candidates domain raw.1).flatMap (fun candidate=>entry Γ domain default decider (candidate,raw))

noncomputable def computableInPolyTime (Γ : Language D) (domain : D≃Fin k) (default : D)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding pointsEncoding (sample Γ domain default decider) := by
  have hd := MachineComposition.comp (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    TaylorBinaryMachine.declarationAdapter
  have hc := MachineComposition.comp hd (candidatesComputableInPolyTime domain)
  have hm := encodedListMapWithContextComputableInPolyTime candidateEncoding pointsEncoding UnboundedParserMachine.inputEncoding
    (entry Γ domain default decider) (entryComputableInPolyTime Γ domain default decider htime)
  simpa only [sample,Function.comp_def,List.flatMap_def] using MachineComposition.comp
    (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
      (idComputableInPolyTime UnboundedParserMachine.inputEncoding)) hm)
    (ListFlattenMachine.computableInPolyTime valuesEncoding)

noncomputable def typedEntry (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) (i : Fin q.declarations.length) (a b : D) : List (Fin q.declarations.length→D) :=
  (PinnedWitnessMachine.typedFind domain default decider (PrefixForkInstances.input q i)
    (PrefixForkInstances.pins i a b)).toList.flatMap (fun φ=>
      [φ∘PrefixForkInstances.first q.declarations.length,φ∘PrefixForkInstances.second i])

theorem entry_canonical [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) (i : Fin q.declarations.length) (a b : D) :
    entry Γ domain default decider ((i.val,(a,b)),BinaryInput.Unbounded.eraseInput q)=
      (typedEntry domain default decider q i a b).map List.ofFn := by
  have hd : q.declarations=List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    exact Subsingleton.elim _ _
  have hs := PinnedWitnessMachine.selected_canonical (d := 0) domain default decider
    (PrefixForkInstances.input q i) (PrefixForkInstances.pins i a b)
  have hp := congrArg (PinnedWitnessMachine.selected Γ domain default decider)
    (PrefixForkWitnessMachine.prepare_erased q i a b)
  have hselected := hp.trans hs
  unfold entry
  rw [hselected]
  simp only [List.flatMap_map,typedEntry,List.map_flatMap]
  apply List.flatMap_congr
  intro φ hφ
  change PrefixForkReadbackMachine.readback default (q.declarations,(i.val,List.ofFn φ))=_
  have hdecls := congrArg (fun decls : List Unit=>
    PrefixForkReadbackMachine.readback default (decls,(i.val,List.ofFn φ))) hd
  exact hdecls.trans (PrefixForkReadbackMachine.readback_canonical default i φ)

theorem typedEntry_sound [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) (i : Fin q.declarations.length) (a b : D) :
    ∀φ∈typedEntry domain default decider q i a b,φ∈q.instance.Solutions := by
  intro φ hφ
  obtain ⟨assignment,ha,hφ⟩ := List.mem_flatMap.mp hφ
  have hfind := Option.mem_toList.mp ha
  have hs := PrefixForkWitnessMachine.find_some_sound domain default decider hdecider q i a b assignment hfind
  rcases List.mem_cons.mp hφ with hφ|hφ
  · subst φ
    exact hs.1
  · have heq := List.mem_singleton.mp hφ
    subst φ
    exact hs.2.1

theorem typedEntry_covers [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) (i : Fin q.declarations.length) (a b : D)
    (hfork : PrefixFork q.instance.Solutions i a b) :
    ∃φ∈typedEntry domain default decider q i a b,∃ψ∈typedEntry domain default decider q i a b,
      (∀x : Fin q.declarations.length,x.val < i.val→φ x=ψ x) ∧ φ i=a ∧ ψ i=b := by
  cases hf : PinnedWitnessMachine.typedFind domain default decider (PrefixForkInstances.input q i)
      (PrefixForkInstances.pins i a b) with
  | none => exact False.elim ((PrefixForkWitnessMachine.find_none_iff domain default decider hdecider q i a b).mp hf hfork)
  | some assignment =>
    have hs := PrefixForkWitnessMachine.find_some_sound domain default decider hdecider q i a b assignment hf
    refine ⟨assignment∘PrefixForkInstances.first q.declarations.length,?_,assignment∘PrefixForkInstances.second i,?_,
      hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩ <;>
      simp only [typedEntry,hf,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,
        List.mem_singleton,or_true,true_or]

theorem typedEntry_length_le (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) (i : Fin q.declarations.length) (a b : D) :
    (typedEntry domain default decider q i a b).length≤2 := by
  unfold typedEntry
  cases PinnedWitnessMachine.typedFind domain default decider (PrefixForkInstances.input q i)
    (PrefixForkInstances.pins i a b) <;> simp

end ImpDichotomy.Complexity.PrefixForkSampleMachine
