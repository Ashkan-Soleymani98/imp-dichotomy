import ImpDichotomy.Complexity.MachinePrefixForkInput

/-! # Actual complete two-copy witnesses for every prefix-fork query

Both fork pins are input data. The same original singleton-CSP program
recovers a full 2n-slot assignment to the literal shared-prefix instance.
The correctness theorem reads its two copies back to original solutions.
-/

namespace ImpDichotomy.Complexity.PrefixForkWitnessMachine

open Turing Computability MachineComposition Algorithm Algebra

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

abbrev Candidate (D : Type) := ℕ×(D×D)
abbrev candidateEncoding := ProductMachine.encoding finEncodingNatBool
  (ProductMachine.encoding (singletonEncoding D) (singletonEncoding D))
abbrev encoding := ProductMachine.encoding (candidateEncoding (D := D)) UnboundedParserMachine.inputEncoding

def prepare (input : Candidate D×BinaryInput.Unbounded.InputData) : PinnedWitnessMachine.Context D :=
  ([(input.1.1,input.1.2.1),(input.2.1.length+input.1.1,input.1.2.2)],
    PrefixForkInputMachine.write (input.1.1,input.2))

noncomputable def prepareComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (PinnedWitnessMachine.contextEncoding (D := D)) prepare := by
  let ev := ProductMachine.encoding (singletonEncoding D) (singletonEncoding D)
  let ec := candidateEncoding (D := D)
  let er := UnboundedParserMachine.inputEncoding
  have hcandidate := productFirstTotalComputableInPolyTime ec er
  have hraw := productSecondTotalComputableInPolyTime ec er
  have hi := MachineComposition.comp hcandidate (productFirstTotalComputableInPolyTime finEncodingNatBool ev)
  have hab := MachineComposition.comp hcandidate (productSecondTotalComputableInPolyTime finEncodingNatBool ev)
  have ha := MachineComposition.comp hab (productFirstTotalComputableInPolyTime (singletonEncoding D) (singletonEncoding D))
  have hb := MachineComposition.comp hab (productSecondTotalComputableInPolyTime (singletonEncoding D) (singletonEncoding D))
  have hdecls := MachineComposition.comp hraw (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
  have hn := MachineComposition.comp hdecls (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hni := MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hi)
    RawFractionMachine.natPairAdapter) natAdditionComputableInPolyTime
  have hp1 := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi ha)
    (FoldMachine.singletonComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))
  have hp2 := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hni hb)
    (FoldMachine.singletonComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))
  have hpins := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp1 hp2)
    (FoldMachine.appendComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))
  have hpaired := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hraw)
    PrefixForkInputMachine.computableInPolyTime
  simpa only [prepare,List.singleton_append,Function.comp_def] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hpins hpaired

noncomputable def find (Γ : Language D) (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (input : Candidate D×BinaryInput.Unbounded.InputData) : Bool×List D :=
  PinnedWitnessMachine.find Γ domain default decider (prepare input)

noncomputable def computableInPolyTime (Γ : Language D) (domain : D≃Fin k) (default : D)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (encoding (D := D)) (WitnessSearchMachine.outputEncoding (D := D))
      (find Γ domain default decider) :=
  MachineComposition.comp prepareComputableInPolyTime (PinnedWitnessMachine.computableInPolyTime Γ domain default decider htime)

theorem prepare_erased (q : Input Γ d) (i : Fin q.declarations.length) (a b : D) :
    prepare ((i.val,(a,b)),BinaryInput.Unbounded.eraseInput q)=
      ((PrefixForkInstances.pins i a b).map (fun p=>(p.1.val,p.2)),
        BinaryInput.Unbounded.eraseInput (PrefixForkInstances.input q i)) := by
  apply Prod.ext
  · simp only [prepare,PrefixForkInstances.pins,List.map_cons,List.map_nil,
      PrefixForkInstances.first,PrefixForkInstances.second,lt_self_iff_false,if_false]
    rfl
  · exact PrefixForkInputMachine.write_erase q i

noncomputable def typedFind (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) (i : Fin q.declarations.length) (a b : D) :
    Option (Fin q.declarations.length→D)×Option (Fin q.declarations.length→D) :=
  let answer:=PinnedWitnessMachine.typedFind domain default decider (PrefixForkInstances.input q i)
    (PrefixForkInstances.pins i a b)
  (answer.map (fun φ=>φ∘PrefixForkInstances.first q.declarations.length),
    answer.map (fun φ=>φ∘PrefixForkInstances.second i))

/-- The exact complete query succeeds precisely at an actual original prefix
fork; no original-solution existence or domain inhabitant is assumed here. -/
theorem find_none_iff [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) (i : Fin q.declarations.length) (a b : D) :
    PinnedWitnessMachine.typedFind domain default decider (PrefixForkInstances.input q i)
      (PrefixForkInstances.pins i a b)=none ↔ ¬PrefixFork q.instance.Solutions i a b := by
  rw [PinnedWitnessMachine.typedFind_none_iff domain default decider hdecider]
  exact not_congr (PrefixForkInstances.fork_iff_pinned_satisfiable q.instance i a b).symm

theorem find_some_sound [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) (i : Fin q.declarations.length) (a b : D)
    (assignment : Fin (PrefixForkInstances.declarations q.declarations.length).length→D)
    (hfind : PinnedWitnessMachine.typedFind domain default decider (PrefixForkInstances.input q i)
      (PrefixForkInstances.pins i a b)=some assignment) :
    (assignment∘PrefixForkInstances.first q.declarations.length)∈q.instance.Solutions ∧
    (assignment∘PrefixForkInstances.second i)∈q.instance.Solutions ∧
    (∀x : Fin q.declarations.length,x.val < i.val→
      assignment (PrefixForkInstances.first q.declarations.length x)=assignment (PrefixForkInstances.second i x)) ∧
    assignment (PrefixForkInstances.first q.declarations.length i)=a ∧
    assignment (PrefixForkInstances.second i i)=b := by
  obtain ⟨hsol,hpins⟩ := PinnedWitnessMachine.typedFind_sound domain default decider hdecider
    (PrefixForkInstances.input q i) (PrefixForkInstances.pins i a b) assignment hfind
  obtain ⟨hfirst,hsecond⟩ := (PrefixForkInstances.problem_solutions q.instance i assignment).mp hsol
  refine ⟨hfirst,hsecond,?_,?_,?_⟩
  · intro x hx
    exact congrArg assignment (PrefixForkInstances.second_before i x hx).symm
  · exact hpins _ _ (by simp [PrefixForkInstances.pins])
  · exact hpins _ _ (by simp [PrefixForkInstances.pins])

end ImpDichotomy.Complexity.PrefixForkWitnessMachine
