import ImpDichotomy.Complexity.MachinePinnedRowWitness

/-!
# Actual full solution witnesses extending supplied pins

The context keeps the original raw input and its base pins on stacks.
Each successive-pin query is sent to the same original singleton-CSP
program. No Taylor reconstruction, membership decider or iterated singleton
solver is used. All-array execution is polynomial once that program has
its genuine finite TM2 certificate.
-/

namespace ImpDichotomy.Complexity.PinnedWitnessMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

abbrev Context (D : Type) := List (ℕ×D)×BinaryInput.Unbounded.InputData
abbrev contextEncoding := PinnedRowQueryMachine.contextEncoding (D := D)

noncomputable def prepare (input : Context D) : List Unit×Context D := (input.2.1,input)

noncomputable def prepareComputableInPolyTime :
    TM2ComputableInPolyTime (contextEncoding (D := D))
      (ProductMachine.encoding UnitVectorMachine.columnsEncoding (contextEncoding (D := D))) (prepare (D := D)) := by
  have hraw := productSecondTotalComputableInPolyTime (NumberedPinMachine.pinsEncoding (D := D)) UnboundedParserMachine.inputEncoding
  have hd := MachineComposition.comp (MachineComposition.comp hraw
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)))
    TaylorBinaryMachine.declarationAdapter
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd (idComputableInPolyTime (contextEncoding (D := D)))

noncomputable def find (Γ : Language D) (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (input : Context D) : Bool×List D :=
  NumberedWitnessMachine.run (PinnedRowWitnessMachine.alphabet domain) default
    (PinnedRowQueryMachine.solve Γ domain decider) (prepare input)

noncomputable def computableInPolyTime (Γ : Language D) (domain : D≃Fin k) (default : D)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime contextEncoding (WitnessSearchMachine.outputEncoding (D := D))
      (find Γ domain default decider) :=
  MachineComposition.comp prepareComputableInPolyTime
    (NumberedWitnessMachine.computableInPolyTime contextEncoding (PinnedRowWitnessMachine.alphabet domain) default
      (PinnedRowQueryMachine.solve Γ domain decider)
      (PinnedRowQueryMachine.solveComputableInPolyTime Γ domain decider htime))

omit [Fintype D] in
theorem find_length (Γ : Language D) (domain : D≃Fin k) (default : D) (decider : Bits→Bool) (input : Context D) :
    (find Γ domain default decider input).2.length=input.2.1.length :=
  NumberedWitnessMachine.run_length _ _ _ _

noncomputable def typedFind (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) (base : List (Fin q.declarations.length×D)) : Option (Fin q.declarations.length→D) :=
  NumberedWitnessMachine.decodeResult default q.declarations.length
    (find Γ domain default decider (base.map (fun p=>(p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q))

omit [Fintype D] in
theorem decode_exact [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) (base : List (Fin q.declarations.length×D)) :
    typedFind domain default decider q base=
      (witnessSearch (PinnedRowWitnessMachine.alphabet domain) default (List.finRange q.declarations.length)
        (fun more=>PinnedSolverMachine.solve Γ domain decider
          ((more++base).map (fun p=>(p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q))).1 := by
  have hd : q.declarations=List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hp : prepare (base.map (fun p=>(p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q)=
      (List.replicate q.declarations.length (),
        (base.map (fun p=>(p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q)) := Prod.ext hd rfl
  unfold typedFind find
  rw [hp]
  apply NumberedWitnessMachine.run_decode
  intro more
  simp only [PinnedRowQueryMachine.solve,List.map_append]

omit [Fintype D] in
theorem oracle_correct (domain : D≃Fin k) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) (base more : List (Fin q.declarations.length×D)) :
    PinnedSolverMachine.solve Γ domain decider
      ((more++base).map (fun p=>(p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q)=true ↔
      HasPinnedWitness (NumberedSingletons.pinnedInstance domain q.instance base).Solutions more := by
  rw [PinnedSolverMachine.solve_correct domain decider hdecider q]
  exact (PinnedRowQueryMachine.pinListSatisfiable_pinned_iff domain q.instance base more).symm

omit [Fintype D] in
theorem typedFind_sound [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) (base : List (Fin q.declarations.length×D)) (φ : Fin q.declarations.length→D)
    (h : typedFind domain default decider q base=some φ) :
    φ∈q.instance.Solutions ∧ ExtendsPins φ base := by
  rw [decode_exact] at h
  have hs := witnessSearch_sound (PinnedRowWitnessMachine.alphabet domain)
    (PinnedRowWitnessMachine.alphabet_complete domain) default (List.finRange q.declarations.length)
    (fun x=>List.mem_finRange x) _ _ (oracle_correct domain decider hdecider q base) φ h
  exact (NumberedSingletons.pinnedInstance_solution_iff domain q.instance base φ).mp hs

omit [Fintype D] in
theorem typedFind_none_iff [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) (base : List (Fin q.declarations.length×D)) :
    typedFind domain default decider q base=none ↔ ¬Reduction.PinListSatisfiable q.instance base := by
  rw [decode_exact]
  have h := witnessSearch_none_iff (PinnedRowWitnessMachine.alphabet domain)
    (PinnedRowWitnessMachine.alphabet_complete domain) default (List.finRange q.declarations.length)
    (fun x=>List.mem_finRange x) _ _ (oracle_correct domain decider hdecider q base)
  apply h.trans
  exact not_congr (by
    constructor
    · rintro ⟨φ,hφ⟩
      exact ⟨φ,(NumberedSingletons.pinnedInstance_solution_iff domain q.instance base φ).mp hφ⟩
    · rintro ⟨φ,hφ⟩
      exact ⟨φ,(NumberedSingletons.pinnedInstance_solution_iff domain q.instance base φ).mpr hφ⟩)

noncomputable def selected (Γ : Language D) (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (input : Context D) : List (List D) :=
  let output:=find Γ domain default decider input
  if output.1 then [output.2] else []

noncomputable def selectedComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (default : D)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime contextEncoding (FoldMachine.listEncoding (LabeledPolynomialMachine.valuesEncoding (D := D)))
      (selected Γ domain default decider) := by
  let ev := LabeledPolynomialMachine.valuesEncoding (D := D)
  have hf := computableInPolyTime Γ domain default decider htime
  have hb := MachineComposition.comp hf (productFirstTotalComputableInPolyTime finEncodingBoolBool ev)
  have hv := MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool ev)
  have hs := MachineComposition.comp hv (FoldMachine.singletonComputableInPolyTime ev)
  have he := constantEncodedComputableInPolyTime (contextEncoding (D := D)) (FoldMachine.listEncoding ev) []
  simpa only [selected,Function.comp_def] using
    ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hb hs he

theorem selected_canonical [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) (base : List (Fin q.declarations.length×D)) :
    selected Γ domain default decider (base.map (fun p=>(p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q)=
      (typedFind domain default decider q base).toList.map List.ofFn := by
  let output:=find Γ domain default decider (base.map (fun p=>(p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q)
  have hlen : output.2.length=q.declarations.length := find_length _ _ _ _ _
  change (if output.1 then [output.2] else [])=_
  change _=(NumberedWitnessMachine.decodeResult default q.declarations.length output).toList.map List.ofFn
  cases hf : output.1
  · simp only [hf,Bool.false_eq_true,if_false,NumberedWitnessMachine.decodeResult,Option.toList_none,List.map_nil]
  · have hd : NumberedWitnessMachine.decodeResult default q.declarations.length output=
        some (NumberedWitnessMachine.arrayAssignment default output.2) := by simp [NumberedWitnessMachine.decodeResult,hf]
    have he := NumberedWitnessMachine.ofFn_of_decodeResult_some default _ output hlen _ hd
    simpa only [hf,if_true,hd,Option.toList_some,List.map_cons,List.map_nil,List.cons.injEq,and_true] using congrArg Prod.snd he

end ImpDichotomy.Complexity.PinnedWitnessMachine
