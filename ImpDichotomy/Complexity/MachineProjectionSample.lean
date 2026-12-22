import ImpDichotomy.Complexity.MachinePinnedWitness
import ImpDichotomy.Complexity.MachineScopePins
import ImpDichotomy.Reconstruction.SemilatticeGenerators

/-!
# Actual full-solution projection samples from pinned CSP

For each fixed-size local coordinate the program extracts at most one
complete original solution extending it. Every variable, pin, and context
is input data on stacks. The projection radius and finite domain are fixed.
The supplied CSP program has an actual binary TM2 execution certificate;
its semantic specification is required only for the sampling correctness.
-/

namespace ImpDichotomy.Complexity.ProjectionSampleMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

abbrev pointsEncoding := FoldMachine.listEncoding (LabeledPolynomialMachine.valuesEncoding (D := D))
abbrev entryEncoding := ProductMachine.encoding (ScopePinMachine.coordinateEncoding (D := D)) UnboundedParserMachine.inputEncoding

noncomputable def entry (Γ : Language D) (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (input : SparseQueryMachine.DomainCoordinate D×BinaryInput.Unbounded.InputData) : List (List D) :=
  PinnedWitnessMachine.selected Γ domain default decider (ScopePinMachine.pins input.1,input.2)

noncomputable def entryComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (default : D)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime entryEncoding pointsEncoding (entry Γ domain default decider) := by
  have hc := productFirstTotalComputableInPolyTime (ScopePinMachine.coordinateEncoding (D := D)) UnboundedParserMachine.inputEncoding
  have hp := MachineComposition.comp hc (ScopePinMachine.computableInPolyTime (D := D))
  have hr := productSecondTotalComputableInPolyTime (ScopePinMachine.coordinateEncoding (D := D)) UnboundedParserMachine.inputEncoding
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hr)
    (PinnedWitnessMachine.selectedComputableInPolyTime Γ domain default decider htime)

noncomputable def prepare (domain : D≃Fin k) (r : ℕ) (raw : BinaryInput.Unbounded.InputData) :
    List (SparseQueryMachine.DomainCoordinate D)×BinaryInput.Unbounded.InputData :=
  (IndicatorCoordinateMachine.coordinates domain r raw.1,raw)

noncomputable def prepareComputableInPolyTime (domain : D≃Fin k) (r : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding
      (ProductMachine.encoding (IndicatorCoordinateMachine.outputEncoding (D := D)) UnboundedParserMachine.inputEncoding)
      (prepare domain r) := by
  have hd := MachineComposition.comp (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    TaylorBinaryMachine.declarationAdapter
  have hc := MachineComposition.comp hd (IndicatorCoordinateMachine.computableInPolyTime domain r)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hc (idComputableInPolyTime UnboundedParserMachine.inputEncoding)

noncomputable def sample (Γ : Language D) (domain : D≃Fin k) (r : ℕ) (default : D) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List (List D) :=
  (IndicatorCoordinateMachine.coordinates domain r raw.1).flatMap (fun c=>entry Γ domain default decider (c,raw))

noncomputable def computableInPolyTime (Γ : Language D) (domain : D≃Fin k) (r : ℕ) (default : D)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding pointsEncoding (sample Γ domain r default decider) := by
  have hm := encodedListMapWithContextComputableInPolyTime (ScopePinMachine.coordinateEncoding (D := D))
    pointsEncoding UnboundedParserMachine.inputEncoding (entry Γ domain default decider)
    (entryComputableInPolyTime Γ domain default decider htime)
  simpa only [sample,prepare,Function.comp_def,List.flatMap_def] using
    MachineComposition.comp (MachineComposition.comp (prepareComputableInPolyTime domain r) hm)
      (ListFlattenMachine.computableInPolyTime (LabeledPolynomialMachine.valuesEncoding (D := D)))

noncomputable def typedSample [DecidableEq D] (domain : D≃Fin k) (r : ℕ) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) : List (Fin q.declarations.length→D) :=
  (finiteIndicatorCoordinates (n := q.declarations.length) domain r).flatMap (fun c=>
    (PinnedWitnessMachine.typedFind domain default decider q (scopePins c.1.val (finiteScopeIndex c.1.val) c.2)).toList)

theorem sample_canonical [DecidableEq D] (domain : D≃Fin k) (r : ℕ) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) : sample Γ domain r default decider (BinaryInput.Unbounded.eraseInput q)=
      (typedSample domain r default decider q).map List.ofFn := by
  have hd : q.declarations=List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  change (IndicatorCoordinateMachine.coordinates domain r q.declarations).flatMap
    (fun c=>entry Γ domain default decider (c,BinaryInput.Unbounded.eraseInput q))=_
  have hcoords : IndicatorCoordinateMachine.coordinates domain r q.declarations=
      SparseQueryMachine.domainCoordinateArray (n := q.declarations.length) domain r :=
    (congrArg (IndicatorCoordinateMachine.coordinates domain r) hd).trans
      (IndicatorCoordinateMachine.coordinates_replicate domain q.declarations.length r)
  rw [hcoords]
  simp only [SparseQueryMachine.domainCoordinateArray,List.flatMap_map,typedSample,List.map_flatMap]
  apply List.flatMap_congr
  intro c _
  rw [entry,ScopePinMachine.pins_coordinateData,PinnedWitnessMachine.selected_canonical]

theorem typedSample_subsets_and_covers [DecidableEq D] (domain : D≃Fin k) (r : ℕ) (default : D)
    (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    {φ | φ∈typedSample domain r default decider q}⊆q.instance.Solutions ∧
      Semilattice.CoversProjections r q.instance.Solutions {φ | φ∈typedSample domain r default decider q} := by
  constructor
  · intro φ hφ
    obtain ⟨c,hc,hφ⟩ := List.mem_flatMap.mp hφ
    obtain hfind := Option.mem_toList.mp hφ
    exact (PinnedWitnessMachine.typedFind_sound domain default decider hdecider q _ φ hfind).1
  · intro U hU φ hφ
    let c : IndicatorCoordinate (Fin q.declarations.length) D r := ⟨⟨U,hU⟩,fun x=>φ x.val⟩
    have hsat : Reduction.PinListSatisfiable q.instance (scopePins c.1.val (finiteScopeIndex c.1.val) c.2) :=
      ⟨φ,hφ,(extendsPins_scopePins_iff _ _ _ _).mpr rfl⟩
    cases hf : PinnedWitnessMachine.typedFind domain default decider q
        (scopePins c.1.val (finiteScopeIndex c.1.val) c.2) with
    | none => exact False.elim ((PinnedWitnessMachine.typedFind_none_iff domain default decider hdecider q _).mp hf hsat)
    | some ψ =>
      have hs := PinnedWitnessMachine.typedFind_sound domain default decider hdecider q _ ψ hf
      refine ⟨ψ,List.mem_flatMap.mpr ⟨c,finiteIndicatorCoordinates_complete domain r c,Option.mem_toList.mpr hf⟩,?_⟩
      intro x hx
      exact congrFun ((extendsPins_scopePins_iff _ _ _ _).mp hs.2) ⟨x,hx⟩

theorem typedSample_length_le [DecidableEq D] (domain : D≃Fin k) (r : ℕ) (default : D)
    (decider : Bits→Bool) (q : Input Γ d) :
    (typedSample domain r default decider q).length≤(finiteIndicatorCoordinates (n := q.declarations.length) domain r).length := by
  rw [typedSample,List.length_flatMap]
  simpa only [Nat.mul_one] using listWeightSum_le_length_mul
    (finiteIndicatorCoordinates (n := q.declarations.length) domain r)
    (fun c=>(PinnedWitnessMachine.typedFind domain default decider q
      (scopePins c.1.val (finiteScopeIndex c.1.val) c.2)).toList.length) 1
    (fun c _=>Option.length_toList_le)

end ImpDichotomy.Complexity.ProjectionSampleMachine
